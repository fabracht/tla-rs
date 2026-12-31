use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::ast::{Expr, InstanceDecl, Selection, Spec};
use crate::lexer::{Lexer, Token, builtin_operator};
use crate::source::Source;
use crate::span::{Span, Spanned};

use super::error::{ParseError, Result};
use super::precedence::{Fixity, operator};

/// What the module being parsed, nested in others, sees of them where it is
/// written.
#[derive(Clone, Default)]
pub(super) struct Enclosing {
    /// The modules around it, innermost last, by their [`Spec::nested`] paths.
    pub(super) modules: Vec<Arc<str>>,
    /// The modules they extend.
    pub(super) extends: Vec<Arc<str>>,
    /// The instances they declare before it.
    pub(super) instances: Vec<InstanceDecl>,
    /// The operators they define before it.
    pub(super) definitions: BTreeSet<Arc<str>>,
    pub(super) theorem_names: BTreeSet<Arc<str>>,
    /// The variables and constants they declare before it, and those they see
    /// themselves.
    pub(super) declared: BTreeSet<Arc<str>>,
    /// The first token of the module nested in them: what they define is written before it.
    pub(super) until: usize,
    /// The names that the nested module has from a module that it extends and that mean something
    /// else around it.
    pub(super) clashing: BTreeSet<Arc<str>>,
    /// The parser of the module around it, if the nested module or one around it has such names:
    /// the text of a definition around it is read there.
    pub(super) parser: Option<std::rc::Rc<Parser>>,
}

/// The new value of an `EXCEPT` update that is being parsed.
#[derive(Clone, Default)]
pub(super) struct NewValue {
    /// How many definitions of a `LET` and `LAMBDA`s of it are around the current token.
    definitions: usize,
    /// The name of the old value, once an `@` is read.
    old_value: Option<Arc<str>>,
    /// Whether one of those definitions reads it: they can be used in the new value of another
    /// `EXCEPT`, whose `@` is not theirs.
    is_read_in_definition: bool,
}

fn writes_side_effect(tokens: &[Spanned<Token>]) -> bool {
    tokens.iter().any(|token| {
        matches!(
            token.value,
            Token::TLCSet | Token::Print | Token::PrintT | Token::Assert
        )
    })
}

fn writes_random_choice(tokens: &[Spanned<Token>]) -> bool {
    tokens
        .iter()
        .any(|token| token.value == Token::RandomElement)
}

/// Whether a call, a definition or the new value of another `EXCEPT` in `value` reads `name`.
fn is_taken_in(name: &Arc<str>, value: &Expr) -> bool {
    let reads = |part: &Expr| {
        crate::eval::visit_subexpressions(part, &|inner| {
            crate::eval::names_of(inner).contains(name)
        })
    };
    crate::eval::visit_subexpressions(value, &|part| match part {
        Expr::Except(_, updates) => updates.iter().any(|(_, new_value)| reads(new_value)),
        Expr::Let(_, definition, _) => reads(definition),
        Expr::Lambda(..) | Expr::FnCall(..) | Expr::QualifiedCall(..) | Expr::CustomOp(..) => {
            reads(part)
        }
        _ => false,
    })
}

#[derive(Clone)]
pub struct Parser {
    pub(super) unclosed_module: Option<ParseError>,
    pub(super) first_definition_error: Option<ParseError>,
    pub(super) tokens: Vec<Spanned<Token>>,
    pub(super) pos: usize,
    pub(super) definitions: BTreeMap<Arc<str>, Expr>,
    pub(super) fn_definitions: BTreeMap<Arc<str>, (Vec<Arc<str>>, Expr)>,
    pub(super) recursive_names: BTreeSet<Arc<str>>,
    pub(super) function_names: BTreeSet<Arc<str>>,
    /// Whether a module of the specification has a side effect, so that the uses of some
    /// definitions are left as names.
    pub(super) has_side_effect: bool,
    /// `Nat` and `Int`, if the outermost module uses them as the sets of the standard modules.
    pub(super) used_standard: Vec<&'static str>,
    /// Whether a module of the specification makes a random choice.
    pub(super) chooses_at_random: bool,
    /// The definitions of the module that are constants and make a random choice through what
    /// other definitions choose.
    pub(super) random_constants: BTreeSet<Arc<str>>,
    /// The definitions of the module that are known to be constants.
    pub(super) constant_definitions: BTreeSet<Arc<str>>,
    /// The ones that can be constants, by an instance or a definition not known yet.
    pub(super) undecided_definitions: BTreeSet<Arc<str>>,
    /// The names of other modules that are known to be constants.
    pub(super) imported_constants: BTreeSet<Arc<str>>,
    /// The names of other modules that can be constants.
    pub(super) imported_candidates: BTreeSet<Arc<str>>,
    /// The ones of `constant_definitions` whose uses are left as names, not inlined.
    pub(super) named_definitions: BTreeSet<Arc<str>>,
    pub(super) variables: Vec<Arc<str>>,
    pub(super) constants: Vec<Arc<str>>,
    pub(super) extends: Vec<Arc<str>>,
    pub(super) assumes: Vec<Expr>,
    pub(super) assume_sites: Vec<crate::ast::AssumeSite>,
    pub(super) instances: Vec<InstanceDecl>,
    pub(super) specification_names: Vec<(Arc<str>, crate::span::Span)>,
    pub(super) warnings: Vec<Spanned<String>>,
    pub(super) fresh_counter: u64,
    /// The new values of the `EXCEPT` updates around the current token, innermost last.
    pub(super) new_values: Vec<NewValue>,
    /// How many binders have a name of [`Self::own_scopes`].
    pub(super) owned_names: usize,
    /// The source text with its precomputed line-start index, so
    /// `column_of` resolves a byte offset by binary search instead of rescanning
    /// from the start on every token — the difference between O(n) and O(n²)
    /// parsing over a large module.
    pub(super) source: Source,
    /// Names bound by an enclosing `LET`. An operator reference whose name is in
    /// scope here must not be inlined from the top-level definitions — the local
    /// `LET` binding shadows it, and inlining would use the wrong (top-level) body.
    pub(super) let_scope: Vec<Arc<str>>,
    /// The first number no name of `with_own_names` holds yet.
    pub(super) named_levels: std::cell::Cell<usize>,
    pub(super) let_instances: Vec<(Arc<str>, Arc<str>)>,
    pub(super) let_arities: Vec<(Arc<str>, usize)>,
    pub(super) call_arguments: Option<(usize, usize)>,
    /// Bullet columns of the junction lists whose items are currently being
    /// parsed, innermost last. An operator at or left of the innermost column ends
    /// the current item, so a nested expression, such as a `LET` body, an `IF`
    /// branch or an implication, stops there instead of swallowing the next bullet
    /// of an enclosing list or the operator the list is an operand of. Brackets
    /// inside an item change nothing, as in SANY.
    pub(super) list_col_stack: Vec<u32>,
    /// The first `/` parsed as integer division, which carries the spec's one
    /// warning for it. With [`Self::slash_defined`] it is an error instead, as a
    /// use of `/` where no definition of it is in scope.
    pub(super) integer_slash: Option<Span>,
    /// Whether the text defines `/` anywhere, in a module, a nested module or a
    /// `LET`: `/` is integer division only in a spec that never defines it.
    pub(super) slash_defined: bool,
    /// Where the modules nested in this one open and close, from the lexer, and
    /// how many of those bounds the parser has passed.
    pub(super) nested_module_bounds: Vec<crate::lexer::NestedModuleBound>,
    pub(super) passed_module_bounds: usize,
    /// The modules nested in this one that closed before the current token, by name.
    pub(super) nested_modules: BTreeMap<Arc<str>, Arc<Spec>>,
    /// The paths by which an `INSTANCE` or `EXTENDS` at the current token names a
    /// nested module, by its name: those of `nested_modules` and of the modules
    /// around this one.
    pub(super) nested_paths: BTreeMap<Arc<str>, Arc<str>>,
    pub(super) enclosing: Enclosing,
    /// Where the module writes each of its definitions, by line and column.
    pub(super) definition_sites: BTreeMap<Arc<str>, (usize, usize)>,
    pub(super) written_names: crate::ast::WrittenNames,
    /// How many instances were declared before the one written at each site.
    pub(super) declared_before: BTreeMap<(usize, usize), usize>,
    /// The infix operators, by their [`crate::ast::infix_key`], that the module defines,
    /// declares or imports. A use of such a symbol resolves to that operator instead of
    /// the built-in one, shadowing it within the module.
    pub(super) user_infix_ops: BTreeSet<Arc<str>>,
    /// The extended names of each nested module, by its path.
    pub(super) extended_names: BTreeMap<Arc<str>, super::standard_names::ExtendedNames>,
    /// The names of standard operators that a module of the text gives another meaning.
    pub(super) own_standard_names: BTreeSet<Arc<str>>,
    /// The names of standard operators that the text applies through an instance.
    pub(super) selected_operators: BTreeSet<Arc<str>>,
    /// The standard modules that a file takes the place of.
    pub(super) replaced_modules: BTreeSet<Arc<str>>,
    pub(super) local_definitions: BTreeSet<Arc<str>>,
    pub(super) infix_params: BTreeSet<Arc<str>>,
    /// The constants declared with parameters (`CONSTANT F(_, _)`) and how many
    /// arguments each takes.
    pub(super) constant_operators: BTreeMap<Arc<str>, usize>,
    /// The cfg's `Op <- Def` substitutions of operators. A use of `Op` that refers
    /// to the overridden definition is left as a call of `Op`, not inlined, and
    /// renamed to `Def` once the module is parsed, where it is not bound.
    pub(super) operator_overrides: super::OperatorOverrides,
    pub(super) theorem_names: std::collections::BTreeSet<Arc<str>>,
    /// The names of the theorems whose statement did not parse, as `ASSUME ... PROVE` does not.
    pub(super) unread_theorems: BTreeSet<Arc<str>>,
    /// The name in the module's `MODULE` header, with the path to it when it is
    /// nested in another ([`Spec::nested`]).
    pub(super) module_name: Option<Arc<str>>,
    pub(super) operator_segments: Vec<super::precedence::OperatorSegment>,
    pub(super) operator_arities: BTreeMap<Arc<str>, Option<usize>>,
    pub(super) written_conjuncts: BTreeMap<Arc<str>, Vec<crate::ast::WrittenConjunct>>,
    /// Where the body of each top-level operator definition is written, which a
    /// subexpression name selects from.
    pub(super) definition_bodies: BTreeMap<Arc<str>, super::subexpression::DefinitionBody>,
    /// Where the body of each operator defined by an enclosing `LET` is written.
    pub(super) let_bodies: Vec<(Arc<str>, super::subexpression::DefinitionBody)>,
    /// The subexpression names of definitions the module does not define.
    pub(super) selection_requests: BTreeMap<Selection, (usize, usize)>,
    /// The subexpression names, requested by the modules using this one, that it
    /// defines when it defines their base.
    pub(super) requested_selections: BTreeSet<Selection>,
}

impl Parser {
    /// The cfg's replacement of the definition `name` refers to in this module:
    /// none when the module declares `name` a constant.
    pub(super) fn override_here(&self, name: &str) -> Option<&super::Override> {
        let replacements = self.operator_overrides.get(name)?;
        let module = self.module_name.as_ref()?;
        if self
            .constants
            .iter()
            .any(|constant| constant.as_ref() == name)
        {
            return None;
        }
        super::replacement_in(replacements, module)
            .filter(|replaced| replaced.users.contains(module))
    }

    /// Whether the cfg replaces the operator `name` refers to in this module.
    pub(super) fn overrides_here(&self, name: &str) -> bool {
        self.override_here(name).is_some()
    }

    /// The operator `params` `body` with every unbound use of an operator the cfg
    /// replaces in this module renamed to its replacement, which no parameter or binder
    /// around the use captures.
    pub(super) fn rename_overridden(
        &self,
        params: &[Arc<str>],
        body: &Expr,
    ) -> (Vec<Arc<str>>, Expr) {
        self.rename_overridden_except(None, params, body)
    }

    /// [`Self::rename_overridden`] for the definition `name` without parameters. In the body of
    /// a recursive function `name[x \in S] == e` its name is a bound one, which the cfg does
    /// not replace.
    pub(super) fn rename_overridden_in_definition(&self, name: &Arc<str>, body: &Expr) -> Expr {
        let is_function = matches!(body, Expr::FnDef(..)) && !self.recursive_names.contains(name);
        self.rename_overridden_except(is_function.then_some(name), &[], body)
            .1
    }

    fn rename_overridden_except(
        &self,
        bound: Option<&Arc<str>>,
        params: &[Arc<str>],
        body: &Expr,
    ) -> (Vec<Arc<str>>, Expr) {
        let renames: Vec<(Arc<str>, Expr)> = self
            .operator_overrides
            .keys()
            .filter(|name| Some(*name) != bound)
            .filter_map(|name| {
                self.override_here(name)
                    .map(|replaced| (name.clone(), Expr::Var(replaced.target.clone())))
            })
            .collect();
        if renames.is_empty() {
            (params.to_vec(), body.clone())
        } else {
            crate::substitution::substitute_operator(params, body, &renames)
        }
    }

    /// [`Self::rename_overridden`] for the parameters and the `WITH` expressions of
    /// `instance`. A parameter that gets another name still stands for the name of the
    /// instanced module that it is written as.
    pub(super) fn rename_overridden_in_instance(&self, instance: &InstanceDecl) -> InstanceDecl {
        let (targets, withs): (Vec<Arc<str>>, Vec<Expr>) =
            instance.substitutions.iter().cloned().unzip();
        let (params, renamed) = self.rename_overridden(&instance.params, &Expr::TupleLit(withs));
        let Expr::TupleLit(withs) = renamed else {
            return instance.clone();
        };
        let implicit = instance
            .params
            .iter()
            .zip(&params)
            .filter(|(written, new)| written != new && !targets.contains(written))
            .map(|(written, new)| (written.clone(), Expr::Var(new.clone())));
        InstanceDecl {
            substitutions: targets.iter().cloned().zip(withs).chain(implicit).collect(),
            params,
            ..instance.clone()
        }
    }

    /// Reads the names of standard operators as identifiers where the module gives them a
    /// meaning of its own, or sees one that is among the `user_infix_ops`.
    pub(super) fn name_own_operators(&mut self) {
        self.own_standard_names = super::standard_names::name_own(
            &mut self.tokens,
            &self.nested_module_bounds,
            &self.user_infix_ops,
            &self.extended_names,
        );
        self.used_standard =
            super::standard_names::used_standard(&self.tokens, &self.nested_module_bounds);
    }

    /// Leaves out the definitions of a module named like a standard one that are word for word
    /// those of the standard module, where the module sees none of the `imported` operators in
    /// them, and extends the part of the standard module that has them instead. Returns the
    /// standard operators that they use.
    pub(super) fn leave_native_definitions(
        &mut self,
        imported: &BTreeSet<Arc<str>>,
    ) -> BTreeSet<&'static str> {
        let Some(module) = self.module_name.clone() else {
            return BTreeSet::new();
        };
        let native = super::standard_text::native_definitions(
            &module,
            &self.tokens,
            &self.nested_module_bounds,
            imported,
        );
        if native.operators.is_empty() {
            return BTreeSet::new();
        }
        self.extends
            .push(crate::stdlib::native_part(&module, &native.operators));
        let mut used = BTreeSet::new();
        for range in native.tokens.into_iter().rev() {
            let left_out = self.tokens.drain(range);
            used.extend(left_out.filter_map(|token| Some(builtin_operator(&token.value)?.0)));
        }
        self.has_side_effect = writes_side_effect(&self.tokens);
        self.chooses_at_random = writes_random_choice(&self.tokens);
        used
    }

    /// Whether `module` is a standard module that no file takes the place of.
    pub(super) fn is_standard_module(&self, module: &str) -> bool {
        crate::stdlib::is_stdlib_module(module) && !self.replaced_modules.contains(module)
    }

    /// Whether a use of `name` is that of a standard operator.
    pub(super) fn is_standard_operator(&self, name: &str) -> bool {
        super::builtin_arity(name).is_some() && !self.own_standard_names.contains(name)
    }

    pub fn new(input: &str) -> Result<Self> {
        let mut lexer = Lexer::new(input);
        let mut tokens = lexer.tokenize_spanned()?;
        let has_side_effect = writes_side_effect(&tokens);
        let chooses_at_random = writes_random_choice(&tokens);
        let selected_operators = super::standard_names::name_qualified(&mut tokens);
        Ok(Self {
            selected_operators,
            replaced_modules: BTreeSet::new(),
            own_standard_names: BTreeSet::new(),
            used_standard: Vec::new(),
            extended_names: BTreeMap::new(),
            has_side_effect,
            chooses_at_random,
            random_constants: BTreeSet::new(),
            unclosed_module: lexer.unclosed_module().map(ParseError::from),
            first_definition_error: None,
            tokens,
            pos: 0,
            source: Source::new("", input),
            definitions: BTreeMap::new(),
            fn_definitions: BTreeMap::new(),
            recursive_names: BTreeSet::new(),
            function_names: BTreeSet::new(),
            constant_definitions: BTreeSet::new(),
            undecided_definitions: BTreeSet::new(),
            imported_constants: BTreeSet::new(),
            imported_candidates: BTreeSet::new(),
            named_definitions: BTreeSet::new(),
            variables: Vec::new(),
            constants: Vec::new(),
            extends: Vec::new(),
            assumes: Vec::new(),
            assume_sites: Vec::new(),
            instances: Vec::new(),
            specification_names: Vec::new(),
            warnings: Vec::new(),
            fresh_counter: 0,
            new_values: Vec::new(),
            owned_names: 0,
            let_scope: Vec::new(),
            named_levels: std::cell::Cell::new(0),
            let_instances: Vec::new(),
            let_arities: Vec::new(),
            call_arguments: None,
            list_col_stack: Vec::new(),
            integer_slash: None,
            slash_defined: false,
            nested_module_bounds: lexer.nested_module_bounds().to_vec(),
            passed_module_bounds: 0,
            nested_modules: BTreeMap::new(),
            nested_paths: BTreeMap::new(),
            enclosing: Enclosing::default(),
            definition_sites: BTreeMap::new(),
            written_names: Default::default(),
            declared_before: BTreeMap::new(),
            user_infix_ops: BTreeSet::new(),
            local_definitions: BTreeSet::new(),
            infix_params: BTreeSet::new(),
            constant_operators: BTreeMap::new(),
            operator_overrides: BTreeMap::new(),
            theorem_names: std::collections::BTreeSet::new(),
            unread_theorems: BTreeSet::new(),
            module_name: super::module_name(input),
            operator_segments: Vec::new(),
            operator_arities: BTreeMap::new(),
            written_conjuncts: BTreeMap::new(),
            definition_bodies: BTreeMap::new(),
            let_bodies: Vec::new(),
            selection_requests: BTreeMap::new(),
            requested_selections: BTreeSet::new(),
        })
    }

    pub(super) fn fresh_tuple_name(&mut self) -> Arc<str> {
        let n = self.fresh_counter;
        self.fresh_counter += 1;
        format!("__tup_{}", n).into()
    }

    pub(super) fn fresh_instance_alias(&mut self, name: &str) -> Arc<str> {
        let n = self.fresh_counter;
        self.fresh_counter += 1;
        crate::substitution::declares_let_instance();
        format!("{name}@{}@{n}", self.dotted_module_name()).into()
    }

    fn dotted_module_name(&self) -> String {
        let module = self.module_name.as_deref().unwrap_or_default();
        module.replace('!', ".")
    }

    /// The new value of an `EXCEPT` update. An `@` that a call, a definition or another
    /// `EXCEPT` takes in gets a name, since what it is then part of can be evaluated where
    /// `@` is the old value of another update.
    pub(super) fn parse_new_value(&mut self) -> Result<Expr> {
        self.new_values.push(NewValue::default());
        let value = self.parse_expr();
        let around = self.new_values.pop().unwrap_or_default();
        let value = value?;
        Ok(match around.old_value {
            Some(name) if around.is_read_in_definition || is_taken_in(&name, &value) => {
                Expr::Let(name, Box::new(Expr::OldValue), Box::new(value))
            }
            Some(name) => crate::substitution::substitute_expr(&value, &[(name, Expr::OldValue)]),
            None => value,
        })
    }

    /// What `parse` reads of a definition of a `LET` or of a `LAMBDA`.
    pub(super) fn within_definition<T>(
        &mut self,
        parse: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        if let Some(around) = self.new_values.last_mut() {
            around.definitions += 1;
        }
        let parsed = parse(self);
        if let Some(around) = self.new_values.last_mut() {
            around.definitions -= 1;
        }
        parsed
    }

    /// `@` at the current place.
    pub(super) fn old_value(&mut self) -> Expr {
        let module = self.dotted_module_name();
        let Some(around) = self.new_values.last_mut() else {
            return Expr::OldValue;
        };
        around.is_read_in_definition |= around.definitions > 0;
        let number = self.fresh_counter;
        let name = around.old_value.get_or_insert_with(|| {
            self.fresh_counter += 1;
            crate::ast::old_value_name(&module, number)
        });
        Expr::Var(name.clone())
    }

    pub(super) fn let_instance_alias(&self, name: &str) -> Option<Arc<str>> {
        self.let_instances
            .iter()
            .find(|(local, _)| local.as_ref() == name)
            .map(|(_, alias)| alias.clone())
    }

    pub fn warnings(&self) -> &[Spanned<String>] {
        &self.warnings
    }

    pub fn take_warnings(&mut self) -> Vec<Spanned<String>> {
        std::mem::take(&mut self.warnings)
    }

    pub(super) fn column_of(&self, byte_offset: u32) -> u32 {
        self.source.layout_column(byte_offset)
    }

    pub(super) fn current_column(&self) -> u32 {
        self.column_of(self.current_span().start)
    }

    pub(super) fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .map(|t| &t.value)
            .unwrap_or(&Token::Eof)
    }

    pub(super) fn peek_n(&self, n: usize) -> &Token {
        self.tokens
            .get(self.pos + n)
            .map(|t| &t.value)
            .unwrap_or(&Token::Eof)
    }

    pub(super) fn current_span(&self) -> Span {
        self.tokens
            .get(self.pos)
            .map(|t| t.span)
            .unwrap_or(Span::empty())
    }

    pub(super) fn previous_span(&self) -> Span {
        self.pos
            .checked_sub(1)
            .and_then(|previous| self.tokens.get(previous))
            .map(|t| t.span)
            .unwrap_or(Span::empty())
    }

    pub(super) fn is_module_prefix(s: &str) -> bool {
        !s.is_empty() && (s.chars().all(|c| c.is_ascii_uppercase()) || s.ends_with('_'))
    }

    /// Whether `name` is detected as the spec's `role` (`Init` or `Next`): the
    /// name itself or a module prefix followed by it (`TPInit`, `M_Next`).
    pub(crate) fn is_behavior_name(name: &str, role: &str) -> bool {
        name == role || name.strip_suffix(role).is_some_and(Self::is_module_prefix)
    }

    pub(super) fn is_invariant_name(name: &str) -> bool {
        for suffix in ["TypeOK", "Inv"] {
            if name.starts_with(suffix) {
                return true;
            }
            if let Some(prefix) = name.strip_suffix(suffix)
                && Self::is_module_prefix(prefix)
            {
                return true;
            }
        }
        name.starts_with("NotSolved")
    }

    pub(super) fn advance(&mut self) -> Token {
        let tok = self.peek().clone();
        if tok != Token::Eof {
            self.pos += 1;
        }
        tok
    }

    pub(super) fn expect(&mut self, expected: Token) -> Result<()> {
        let span = self.current_span();
        let tok = self.advance();
        if tok == expected {
            Ok(())
        } else {
            Err(ParseError::new(format!("unexpected {tok}"))
                .with_span(span)
                .with_context(format!("{expected}"), format!("{tok}")))
        }
    }

    pub(super) fn expect_ident(&mut self) -> Result<Arc<str>> {
        let span = self.current_span();
        match self.advance() {
            Token::Ident(s) => Ok(s),
            other => Err(ParseError::new(format!("unexpected {other}"))
                .with_span(span)
                .with_context("identifier", format!("{other}"))),
        }
    }

    /// Skips a theorem or proof up to the next unit. An `ASSUME ... PROVE` in it is
    /// part of the proof, not a module `ASSUME`, and a definition in a `LET` it
    /// opened, after a proof step's `DEFINE` or a step label
    /// (`<1> P(b) == ...  R == ...`, also on the label's next lines) is local to it, as is an
    /// `INSTANCE` or `RECURSIVE` there and a `CONSTANT` or `VARIABLE` declared by an `ASSUME` (`ASSUME NEW CONSTANT c, VARIABLE v PROVE ...`).
    pub(super) fn skip_to_next_definition(&mut self) {
        let mut open_lets = 0usize;
        let mut defining = false;
        loop {
            let after_step = self
                .pos
                .checked_sub(1)
                .is_some_and(|label| self.is_step_label(label));
            defining |=
                after_step && matches!(self.peek(), Token::Ident(_)) && self.at_unit_start();
            let proof_local = ((open_lets > 0 || defining || after_step)
                && matches!(self.peek(), Token::Ident(_) | Token::Recursive))
                || (after_step && *self.peek() == Token::Instance)
                || self.at_instance_body();
            let proof_assume = *self.peek() == Token::Assume && self.assume_has_prove();
            if self.at_unit_start()
                && !proof_local
                && !proof_assume
                && !self.declared_by_assume(self.pos)
            {
                return;
            }
            match self.advance() {
                Token::Let => open_lets += 1,
                Token::Def => open_lets = open_lets.saturating_sub(1),
                Token::Define => defining = true,
                _ => {}
            }
        }
    }

    /// Whether the current token is the `INSTANCE` of a named instance, `I == INSTANCE M`.
    fn at_instance_body(&self) -> bool {
        *self.peek() == Token::Instance && self.previous_token(self.pos) == Some(&Token::EqEq)
    }

    /// Skips the rest of a definition that did not parse, from the token after its
    /// name. The definitions of a `LET` that has its `IN` belong to it; a `LET` without
    /// one does not hide the units after it.
    pub(super) fn skip_failed_definition(&mut self) {
        while !matches!(self.peek(), Token::EqEq | Token::Eof) {
            self.advance();
        }
        self.advance();
        if *self.peek() == Token::Instance {
            self.advance();
        }
        while !self.at_unit_start() {
            match self.end_of_let() {
                Some(end) => self.pos = end,
                None => {
                    self.advance();
                }
            }
        }
    }

    /// The position after the `IN` of the `LET` at the current position, when it has one before
    /// a unit that no `LET` can hold.
    fn end_of_let(&self) -> Option<usize> {
        let mut open_lets = 0usize;
        for (index, token) in self.tokens.iter().enumerate().skip(self.pos) {
            match token.value {
                Token::Let => open_lets += 1,
                Token::Def => open_lets = open_lets.checked_sub(1)?,
                Token::Eof
                | Token::Module
                | Token::Extends
                | Token::Variables
                | Token::Constants
                | Token::Assume
                | Token::Axiom
                | Token::Theorem
                | Token::Lemma => return None,
                _ => {}
            }
            if open_lets == 0 {
                return (index > self.pos).then_some(index + 1);
            }
        }
        None
    }

    /// A separator the top level skips between units.
    pub(super) fn is_separator(token: &Token) -> bool {
        matches!(
            token,
            Token::Semicolon | Token::Dollar | Token::Pipe | Token::Caret | Token::Ampersand
        )
    }

    fn previous_token(&self, index: usize) -> Option<&Token> {
        index
            .checked_sub(1)
            .and_then(|previous| self.tokens.get(previous))
            .map(|token| &token.value)
    }

    /// Whether the token at `index` is the label that starts a proof step, not a
    /// step named in a `BY`, `USE` or `HIDE` list (`BY <1>2,` then `<1>3` on the
    /// next line) or in a formula (`BY x = 0 => <1>1`).
    fn is_step_label(&self, index: usize) -> bool {
        let step = self.tokens.get(index).map(|token| &token.value);
        step == Some(&Token::ProofStep) && !self.lists_steps(index) && !self.is_operand(index)
    }

    /// Whether the token before `index` is one that an expression follows.
    fn is_operand(&self, index: usize) -> bool {
        self.previous_token(index).is_some_and(|token| {
            matches!(
                token,
                Token::LParen
                    | Token::LBracket
                    | Token::LBrace
                    | Token::LAngle
                    | Token::Colon
                    | Token::LabelSep
                    | Token::EqEq
                    | Token::RightArrow
                    | Token::If
                    | Token::Then
                    | Token::Else
                    | Token::Case
                    | Token::Def
                    | Token::Prove
                    | Token::Assume
            ) || (operator(token, Fixity::Prefix).is_some()
                || operator(token, Fixity::Infix).is_some())
                && !index
                    .checked_sub(1)
                    .is_some_and(|at| self.names_operator(at))
        })
    }

    /// Whether the operator symbol at `index` only names the operator, as in `BY DEF \prec`,
    /// `BY DEF Q, ++` or `BY DEF N!\prec`.
    fn names_operator(&self, index: usize) -> bool {
        match self.previous_token(index) {
            Some(Token::ProofDef | Token::Bang) => true,
            Some(Token::Comma) => self.tokens.get(index).is_some_and(|token| {
                token.value == Token::Minus || operator(&token.value, Fixity::Prefix).is_none()
            }),
            _ => false,
        }
    }

    /// Whether the token before `index` opens or continues a list that names
    /// proof steps: `BY`, `USE`, `HIDE`, `ONLY`, `DEF`, `DEFS` or a comma.
    fn lists_steps(&self, index: usize) -> bool {
        match self.previous_token(index) {
            Some(Token::Comma | Token::ProofDef) => true,
            Some(Token::By) => index
                .checked_sub(1)
                .and_then(|previous| self.tokens.get(previous))
                .is_some_and(|previous| {
                    matches!(
                        self.source.slice(previous.span),
                        "BY" | "USE" | "HIDE" | "ONLY"
                    )
                }),
            _ => false,
        }
    }

    /// Whether the token at `index` is a `CONSTANT` or `VARIABLE` that an
    /// `ASSUME` declares (after `ASSUME`, `NEW` or a comma), not a module
    /// declaration.
    fn declared_by_assume(&self, index: usize) -> bool {
        matches!(
            self.tokens.get(index).map(|token| &token.value),
            Some(Token::Constants | Token::Variables)
        ) && matches!(
            self.previous_token(index),
            Some(Token::Assume | Token::New | Token::Comma)
        )
    }

    /// Whether a `PROVE` follows the `ASSUME` at the current position before the
    /// next unit, making it an `ASSUME ... PROVE` statement of a proof. An
    /// `ASSUME ... PROVE` nested in its assumptions, and the definitions of a
    /// `LET` in them, are skipped over.
    fn assume_has_prove(&self) -> bool {
        let mut nested = 0usize;
        let mut open_lets = 0usize;
        for (index, token) in self.tokens.iter().enumerate().skip(self.pos + 1) {
            match &token.value {
                Token::Prove if nested == 0 => return true,
                Token::Prove => nested -= 1,
                Token::Assume => nested += 1,
                Token::Let => open_lets += 1,
                Token::Def => open_lets = open_lets.saturating_sub(1),
                Token::Constants | Token::Variables if self.declared_by_assume(index) => {}
                Token::Eof
                | Token::Module
                | Token::Extends
                | Token::Variables
                | Token::Constants
                | Token::Theorem
                | Token::Axiom
                | Token::Lemma
                | Token::ProofStep
                | Token::Qed
                | Token::ProofDef
                | Token::Recursive
                | Token::Local
                | Token::Instance => return false,
                Token::Ident(_)
                    if open_lets == 0
                        && matches!(
                            self.tokens.get(index + 1).map(|next| &next.value),
                            Some(Token::EqEq)
                        ) =>
                {
                    return false;
                }
                _ => {}
            }
        }
        false
    }

    /// Whether the next token starts a module unit: a declaration, an `ASSUME`,
    /// `THEOREM` or proof step, or a definition (`Name ==`, `Name(...) ==`,
    /// `f[...] ==` or `a \op b ==`).
    pub(super) fn at_unit_start(&self) -> bool {
        match self.peek() {
            Token::Eof
            | Token::Module
            | Token::Extends
            | Token::Variables
            | Token::Constants
            | Token::Assume
            | Token::Axiom
            | Token::Theorem
            | Token::Recursive
            | Token::Local
            | Token::Instance
            | Token::Lemma
            | Token::ProofStep
            | Token::By
            | Token::Take
            | Token::New
            | Token::Prove
            | Token::Qed
            | Token::ProofDef => true,
            Token::Ident(_) => match self.peek_n(1) {
                Token::EqEq => true,
                Token::LParen => self.group_then_eqeq(self.pos + 1, &Token::LParen, &Token::RParen),
                Token::LBracket => {
                    self.group_then_eqeq(self.pos + 1, &Token::LBracket, &Token::RBracket)
                }
                tok => {
                    Self::infix_op_name(tok).is_some()
                        && matches!(self.peek_n(2), Token::Ident(_))
                        && *self.peek_n(3) == Token::EqEq
                }
            },
            _ => false,
        }
    }

    fn group_then_eqeq(&self, open: usize, opening: &Token, closing: &Token) -> bool {
        let mut depth = 0usize;
        for (index, token) in self.tokens.iter().enumerate().skip(open) {
            if token.value == *opening {
                depth += 1;
            } else if token.value == *closing {
                depth -= 1;
                if depth == 0 {
                    return self
                        .tokens
                        .get(index + 1)
                        .is_some_and(|next| next.value == Token::EqEq);
                }
            } else if token.value == Token::Eof {
                return false;
            }
        }
        false
    }
}
