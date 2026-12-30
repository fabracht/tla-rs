use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::ast::{
    CommunityOperator, Expr, FairnessConstraint, InstanceDecl, LivenessProperty, NestedScope,
    Selection, Spec, TlcExtOperator, UnparsedDefinition, WrittenConjunct, infix_key, infix_symbol,
    name_shown,
};
use crate::lexer::{NestedModuleBound, Token};
use crate::span::{Span, Spanned};

use super::error::{ParseError, Result};
use super::lexing::{Enclosing, Parser};
use super::subexpression::DefinitionBody;

/// How deep modules may nest: each level is parsed, resolved and dropped by
/// recursion.
const MAX_MODULE_NESTING: usize = 256;

/// Where the brackets opened by the tokens of a definition body, which begins at `start`,
/// are closed.
struct Brackets {
    start: usize,
    closing: Vec<Option<usize>>,
}

impl Brackets {
    fn closing(&self, open: usize) -> Option<usize> {
        self.closing.get(open - self.start).copied().flatten()
    }
}

enum Definition {
    Operator {
        params: Option<Vec<Arc<str>>>,
        body: Expr,
    },
    Infix {
        symbol: Arc<str>,
        params: Vec<Arc<str>>,
        body: Expr,
    },
    Instance(InstanceDecl),
    Function(Expr),
}

/// What [`Parser::behavior_conjuncts`] collects.
#[derive(Default)]
struct BehaviorConjuncts {
    fairness: Vec<FairnessConstraint>,
    quantified_fairness: Vec<(Arc<str>, Expr, Expr)>,
    liveness_properties: Vec<LivenessProperty>,
}

/// Whether `body`, as written, uses one of `names`, that of an instance among them.
pub(super) fn uses_one_of(body: &Expr, names: &BTreeSet<Arc<str>>) -> bool {
    let is_used = |name: &Arc<str>| {
        let first = name.split('!').next().unwrap_or(name);
        names.contains(name) || names.contains(first)
    };
    crate::eval::visit_subexpressions(body, &|part| match part {
        Expr::QualifiedCall(instance, ..) => uses_one_of(instance, names),
        _ => crate::eval::names_of(part).iter().any(is_used),
    })
}

impl Parser {
    /// The [`infix_key`] of the operator `tok`, when a module may define it.
    pub(super) fn infix_op_name(tok: &Token) -> Option<Arc<str>> {
        let symbol = match tok {
            Token::CustomOp(name) => return Some(name.clone()),
            Token::BagAdd => "oplus",
            Token::BagSub => "ominus",
            Token::Concat => "o",
            Token::Ampersand => "&",
            Token::Pipe => "|",
            Token::Dollar => "$",
            Token::ColonGt => ":>",
            Token::AtAt => "@@",
            Token::Slash => "/",
            _ => return None,
        };
        Some(infix_key(symbol))
    }

    /// Whether `name` is the infix operator `/`.
    pub(super) fn is_slash(name: &str) -> bool {
        infix_symbol(name) == Some("/")
    }

    /// Parses the nested modules that open before the current token, each as a
    /// module of its own, and moves past them.
    fn pass_nested_modules(&mut self) -> Result<()> {
        while let Some(NestedModuleBound::Open(name, open)) = self
            .nested_module_bounds
            .get(self.passed_module_bounds)
            .cloned()
            .filter(|_| *self.peek() != Token::Eof)
            && self.current_span().start >= open
        {
            self.parse_nested_module(name)?;
        }
        Ok(())
    }

    /// The `MODULE` in the header of the nested module that opens at the next bound.
    fn next_module_header(&self) -> Span {
        let after = match self.nested_module_bounds.get(self.passed_module_bounds) {
            Some(NestedModuleBound::Open(_, after)) => *after as usize,
            _ => return self.current_span(),
        };
        let keyword = "MODULE";
        let before = self.source.text().get(..after).unwrap_or_default();
        before.rfind(keyword).map_or(self.current_span(), |start| {
            Span::new(start as u32, (start + keyword.len()) as u32)
        })
    }

    /// Parses the module `name` that opens at the next bound, seeing what is
    /// declared before it, and leaves out of this module what it declares.
    fn parse_nested_module(&mut self, name: Arc<str>) -> Result<()> {
        if self.enclosing.modules.len() >= MAX_MODULE_NESTING {
            return Err(ParseError::new(format!(
                "module `{name}` is nested in more than {MAX_MODULE_NESTING} modules, which tla-rs does not support"
            ))
            .with_span(self.current_span()));
        }
        if self.nested_modules.contains_key(&name) {
            let message = format!("multiple definitions of the module `{name}`");
            return Err(ParseError::new(message).with_span(self.next_module_header()));
        }
        let first = self.passed_module_bounds + 1;
        let mut depth = 1usize;
        let close = self.nested_module_bounds[first..]
            .iter()
            .position(|bound| {
                match bound {
                    NestedModuleBound::Open(..) => depth += 1,
                    NestedModuleBound::Close(_) => depth -= 1,
                }
                depth == 0
            })
            .map_or(self.nested_module_bounds.len(), |at| first + at);
        let end = match self.nested_module_bounds.get(close) {
            Some(NestedModuleBound::Close(offset)) => self
                .tokens
                .iter()
                .position(|token| token.value == Token::Eof || token.span.start >= *offset),
            _ => None,
        }
        .unwrap_or(self.tokens.len().saturating_sub(1));

        let outer = self.module_name.clone().unwrap_or_default();
        let path: Arc<str> = format!("{outer}!{name}").into();
        let mut nested = self.nested_parser(path.clone(), first..close, end);
        let spec = stacker::maybe_grow(
            crate::eval::STACK_RED_ZONE,
            crate::eval::STACK_GROWTH,
            || nested.parse_spec(),
        )?;
        self.warnings = nested.warnings;
        self.first_definition_error = nested.first_definition_error;
        self.fresh_counter = nested.fresh_counter;
        self.named_levels = nested.named_levels;
        self.integer_slash = nested.integer_slash;
        self.slash_defined = nested.slash_defined;
        for selection in &nested.selections_around {
            self.define_selection_for_nested(selection);
        }
        self.nested_modules.insert(name.clone(), Arc::new(spec));
        self.nested_paths.insert(name, path);
        self.passed_module_bounds = close + 1;
        self.pos = end;
        Ok(())
    }

    /// The parser of the nested module at `path`, whose tokens go from the
    /// current one to `end` and whose own nested modules are those of `bounds`:
    /// it starts with the names in scope here.
    fn nested_parser(&self, path: Arc<str>, bounds: std::ops::Range<usize>, end: usize) -> Parser {
        let mut tokens = self.tokens[..end].to_vec();
        let end_span = tokens.last().map_or(Span::empty(), |token| token.span);
        tokens.push(Spanned::new(Token::Eof, end_span));
        let extended = self.extended_names.get(&path).cloned().unwrap_or_default();
        let enclosing = Enclosing {
            modules: self
                .enclosing
                .modules
                .iter()
                .chain(&self.module_name)
                .cloned()
                .collect(),
            extends: self
                .extends
                .iter()
                .chain(&self.enclosing.extends)
                .cloned()
                .collect(),
            instances: self
                .enclosing
                .instances
                .iter()
                .chain(&self.instances)
                .cloned()
                .collect(),
            definitions: self
                .definitions
                .keys()
                .chain(self.fn_definitions.keys())
                .chain(&self.enclosing.definitions)
                .cloned()
                .collect(),
            theorem_names: self.theorem_names.clone(),
            declared: self
                .variables
                .iter()
                .chain(&self.constants)
                .cloned()
                .collect(),
            until: self.pos,
            clashing: BTreeSet::new(),
            referred: self.enclosing.referred.clone(),
            parser: (self.enclosing.parser.is_some() || !extended.is_empty())
                .then(|| std::rc::Rc::new(self.clone())),
        };
        let mut nested = Parser {
            tokens,
            module_name: Some(path),
            nested_module_bounds: self.nested_module_bounds[bounds].to_vec(),
            passed_module_bounds: 0,
            nested_modules: BTreeMap::new(),
            enclosing,
            extends: Vec::new(),
            instances: Vec::new(),
            assumes: Vec::new(),
            assume_sites: Vec::new(),
            specification_names: Vec::new(),
            local_definitions: BTreeSet::new(),
            selection_requests: BTreeMap::new(),
            selections_around: BTreeSet::new(),
            definition_sites: BTreeMap::new(),
            written_names: Default::default(),
            ..self.clone()
        };
        nested.enclosing.clashing =
            nested.refer_to_users_around(extended.keys().cloned().collect());
        for (name, is_standard) in extended {
            nested.forget_from_around(&name, is_standard);
        }
        nested
    }

    /// Leaves out the bodies of what the modules around this nested one define with one of
    /// `names`, which mean something else in it. A use of such a definition stays a reference to
    /// it, for an instance of the module to resolve where it is declared. Returns `names` and
    /// those of these definitions.
    fn refer_to_users_around(&mut self, mut names: BTreeSet<Arc<str>>) -> BTreeSet<Arc<str>> {
        let mut all = names.clone();
        let extended = names.clone();
        for definition in self.enclosing.referred.values_mut() {
            definition.other_names.extend(extended.iter().cloned());
        }
        loop {
            let uses = |body: &Expr| uses_one_of(body, &names);
            let constants = self.definitions.iter().filter(|(_, body)| uses(body));
            let operators = self
                .fn_definitions
                .iter()
                .filter(|(_, (_, body))| uses(body));
            let users: BTreeSet<Arc<str>> = constants
                .map(|(name, _)| name.clone())
                .chain(operators.map(|(name, _)| name.clone()))
                .collect();
            if users.is_empty() {
                return all;
            }
            all.extend(users.iter().cloned());
            for user in &users {
                self.note_referred(user, &extended);
            }
            for user in &users {
                self.definitions.remove(user);
                self.fn_definitions.remove(user);
            }
            names = users;
        }
    }

    /// Notes the definition `name` around this nested module, with those that it uses, among
    /// what the module refers to by name. The module has the names `extended` from elsewhere.
    fn note_referred(&mut self, name: &Arc<str>, extended: &BTreeSet<Arc<str>>) {
        let mut pending = vec![name.clone()];
        while let Some(name) = pending.pop() {
            if self.enclosing.referred.contains_key(&name) {
                continue;
            }
            let (params, body) = match (self.definitions.get(&name), self.fn_definitions.get(&name))
            {
                (Some(body), _) => {
                    let body = self.rename_overridden_in_definition(&name, body);
                    (Vec::new(), body)
                }
                (None, Some((params, body))) => self.rename_overridden(params, body),
                (None, None) => continue,
            };
            pending.extend(crate::substitution::names_read_by(&body));
            let definition = crate::ast::ReferredDefinition {
                params,
                body: Arc::new(body),
                other_names: extended.clone(),
            };
            self.enclosing.referred.insert(name, definition);
        }
    }

    /// Leaves out what the modules around this nested one define or declare as `name`, which it
    /// has from a module that it extends.
    fn forget_from_around(&mut self, name: &Arc<str>, is_standard: bool) {
        self.definitions.remove(name);
        self.fn_definitions.remove(name);
        self.operator_arities.remove(name);
        self.written_conjuncts.remove(name);
        self.definition_bodies.remove(name);
        self.constant_operators.remove(name);
        self.recursive_names.remove(name);
        self.function_names.remove(name);
        self.constant_definitions.remove(name);
        self.undecided_definitions.remove(name);
        self.named_definitions.remove(name);
        self.theorem_names.remove(name);
        self.variables.retain(|other| other != name);
        self.constants.retain(|other| other != name);
        self.enclosing.definitions.remove(name);
        self.enclosing.theorem_names.remove(name);
        self.enclosing.declared.remove(name);
        self.enclosing
            .instances
            .retain(|instance| instance.alias.as_ref() != Some(name));
        if is_standard {
            self.user_infix_ops.remove(name);
        } else if crate::ast::infix_symbol(name).is_some() || super::builtin_arity(name).is_some() {
            self.user_infix_ops.insert(name.clone());
        }
    }

    /// Leaves out of a nested module the definitions of the modules around it,
    /// and declares their names as constants of it: an instance of the module
    /// then takes them from where it is declared, by the implicit substitution.
    /// Returns every name the module sees of those around it.
    fn declare_enclosing_names(&mut self) -> BTreeSet<Arc<str>> {
        let inherited = std::mem::take(&mut self.enclosing.definitions);
        let own = |name: &Arc<str>| !inherited.contains(name);
        self.definitions.retain(|name, _| own(name));
        self.fn_definitions.retain(|name, _| own(name));
        self.operator_arities.retain(|name, _| own(name));
        self.written_conjuncts.retain(|name, _| own(name));
        let theorems = std::mem::take(&mut self.enclosing.theorem_names);
        self.theorem_names.retain(|name| !theorems.contains(name));
        let instances = self
            .enclosing
            .instances
            .iter()
            .filter_map(|instance| instance.alias.clone());
        let mut captured = std::mem::take(&mut self.enclosing.declared);
        for name in inherited.into_iter().chain(instances) {
            if !self.constants.contains(&name) && !self.variables.contains(&name) {
                self.constants.push(name.clone());
                captured.insert(name);
            }
        }
        captured
    }

    /// The module an `INSTANCE` or `EXTENDS` of `name` refers to here: the path
    /// of a nested module, else the module file `name`.
    pub(super) fn module_reference(&self, name: Arc<str>) -> Arc<str> {
        self.nested_paths.get(&name).cloned().unwrap_or(name)
    }

    pub fn parse_spec(&mut self) -> Result<Spec> {
        let mut init = None;
        let mut next = None;
        let mut invariants = Vec::new();
        let mut invariant_names = Vec::new();

        loop {
            self.pass_nested_modules()?;
            if *self.peek() == Token::Eof {
                break;
            }
            self.list_col_stack.clear();
            self.let_scope.clear();
            self.let_instances.clear();
            self.let_arities.clear();
            match self.peek() {
                Token::Module => {
                    self.advance();
                    let name = self.expect_ident()?;
                    self.module_name.get_or_insert(name);
                }
                Token::Extends => {
                    self.advance();
                    let modules = self.parse_var_list()?;
                    if modules
                        .iter()
                        .any(|module| matches!(module.as_ref(), "Reals" | "RealTime"))
                    {
                        self.user_infix_ops.insert(infix_key("/"));
                    }
                    let modules: Vec<Arc<str>> = modules
                        .into_iter()
                        .map(|module| self.module_reference(module))
                        .collect();
                    self.extends.extend(modules);
                }
                Token::Variables => {
                    self.advance();
                    let declared = self.parse_declared_names(true)?;
                    self.variables.extend(declared);
                }
                Token::Constants => {
                    self.advance();
                    let declared = self.parse_declared_names(false)?;
                    self.constants.extend(declared);
                }
                Token::Assume | Token::Axiom => {
                    let assumed = self.advance() == Token::Assume;
                    let named = match self.peek().clone() {
                        Token::Ident(name) if *self.peek_n(1) == Token::EqEq => {
                            self.check_theorem_name(&name)?;
                            self.advance();
                            self.advance();
                            Some(name)
                        }
                        _ => None,
                    };
                    let (line, column) = self.source.line_col(self.current_span().start);
                    let declared = self.instances.len();
                    let expr = self.parse_expr()?;
                    let (_, expr) = self.own_scopes(Vec::new(), expr, declared);
                    if let Some(name) = named
                        && !self.constants.contains(&name)
                        && !self.variables.contains(&name)
                    {
                        self.theorem_names.insert(name.clone());
                        self.definitions.insert(name, expr.clone());
                    }
                    if assumed {
                        self.assumes.push(expr);
                        self.assume_sites.push(crate::ast::AssumeSite {
                            module: self.module_name.clone(),
                            line,
                            column,
                        });
                    }
                }
                Token::Theorem | Token::Lemma => {
                    self.advance();
                    if let Token::Ident(name) = self.peek().clone()
                        && *self.peek_n(1) == Token::EqEq
                        && !self.constants.contains(&name)
                        && !self.variables.contains(&name)
                    {
                        self.check_theorem_name(&name)?;
                        self.advance();
                        self.advance();
                        let start = self.pos;
                        let warnings = self.warnings.len();
                        let integer_slash = self.integer_slash;
                        let declared = self.instances.len();
                        match self.parse_expr() {
                            Ok(expr)
                                if self.at_unit_start()
                                    || matches!(self.peek(), Token::Ident(word) if word.as_ref() == "PROOF") =>
                            {
                                let (_, expr) = self.own_scopes(Vec::new(), expr, declared);
                                self.theorem_names.insert(name.clone());
                                self.definitions.insert(name, expr);
                                if !self.at_unit_start() {
                                    self.skip_to_next_definition();
                                }
                                continue;
                            }
                            _ => {
                                self.pos = start;
                                self.instances.truncate(declared);
                                self.warnings.truncate(warnings);
                                self.integer_slash = integer_slash;
                                self.unread_theorems.insert(name);
                            }
                        }
                    }
                    self.skip_to_next_definition();
                }
                Token::Recursive => {
                    self.advance();
                    for (name, _, span) in self.parse_recursive_declaration()? {
                        self.check_defined_once(&name, span)?;
                        if self.written_names.declarations.contains_key(&name)
                            && !self.left_let_open
                        {
                            let shown = name_shown(&name);
                            let message = format!("multiple declarations of `{shown}`");
                            return Err(ParseError::new(message).with_span(span));
                        }
                        self.record_declaration(&name, span);
                    }
                }
                Token::Local => {
                    self.advance();
                    if *self.peek() == Token::Instance {
                        self.advance();
                        let declared = self.instances.len();
                        let inst = self.parse_instance(None, Vec::new())?;
                        let inst = self.own_scopes_of_instance(inst, declared);
                        self.instances.push(InstanceDecl {
                            local: true,
                            ..inst
                        });
                    } else if let Token::Ident(name) = self.peek().clone() {
                        let infix = Self::infix_op_name(self.peek_n(1));
                        self.local_definitions.insert(infix.unwrap_or(name));
                        self.skip_to_next_definition();
                    }
                }
                Token::Instance => {
                    self.advance();
                    let declared = self.instances.len();
                    let inst = self.parse_instance(None, Vec::new())?;
                    let inst = self.own_scopes_of_instance(inst, declared);
                    self.instances.push(inst);
                }
                Token::ProofStep
                | Token::By
                | Token::New
                | Token::Prove
                | Token::Qed
                | Token::ProofDef
                | Token::Enabled => {
                    self.advance();
                    self.skip_to_next_definition();
                }
                tok if Self::is_separator(tok) => {
                    self.advance();
                }
                Token::Ident(name) => {
                    let name = name.clone();
                    let name_span = self.current_span();
                    let name_pos = self.pos;
                    let has_definition_header = self.at_unit_start();
                    self.advance();
                    let infix = match (Self::infix_op_name(self.peek()), self.peek_n(1)) {
                        (Some(symbol), Token::Ident(rhs)) if *self.peek_n(2) == Token::EqEq => {
                            Some((symbol, rhs.clone()))
                        }
                        _ => None,
                    };
                    let column = self.column_of(name_span.start);
                    let declared = self.instances.len();
                    let definition = match &infix {
                        Some((symbol, _)) => {
                            self.parse_infix_definition(name.clone(), symbol.clone(), column)
                        }
                        None => self.parse_definition(&name, column),
                    };
                    let definition = match definition {
                        Ok(definition) => definition,
                        Err(error) if !has_definition_header => return Err(error),
                        Err(error) => {
                            self.instances.truncate(declared);
                            self.recover_definition(&name, name_pos, name_span, infix, error)
                        }
                    };
                    let definition = self.owning_scopes(definition, declared);
                    let defined = match &definition {
                        Definition::Infix { symbol, .. } => symbol,
                        _ => &name,
                    };
                    if self.enclosing.definitions.contains(defined) {
                        return Err(ParseError::new(format!(
                            "multiple definitions of `{}`: a module around this one defines it",
                            name_shown(defined)
                        ))
                        .with_span(name_span));
                    }
                    if self.repeats_an_instance(&definition) {
                        self.instances.truncate(declared);
                        let message = format!(
                            "`{name}` is an instance of this module already; the first one counts"
                        );
                        self.warnings.push(Spanned::new(message, name_span));
                        continue;
                    }
                    self.check_defined_once(defined, name_span)?;
                    self.definition_sites
                        .insert(defined.clone(), self.source.line_char_col(name_span.start));
                    self.slash_defined |= Self::is_slash(defined);
                    match definition {
                        Definition::Infix {
                            symbol,
                            params,
                            body,
                        } => {
                            self.user_infix_ops.insert(symbol.clone());
                            self.classify_definition(&symbol, Some(&params), &body);
                            self.fn_definitions.insert(symbol, (params, body));
                        }
                        Definition::Instance(inst) => self.instances.push(InstanceDecl {
                            local: self.local_definitions.contains(&name),
                            ..inst
                        }),
                        Definition::Function(body) => {
                            let body = self.replacement(&name).map_or(body, Expr::Var);
                            let body = self.with_one_choice(&name, body);
                            self.function_names.insert(name.clone());
                            self.classify_definition(&name, None, &body);
                            self.definitions.insert(name, body);
                        }
                        Definition::Operator { params, body } => {
                            let body = match self.replacement(&name) {
                                Some(target) => match &params {
                                    Some(params) => Expr::FnCall(
                                        target,
                                        params.iter().cloned().map(Expr::Var).collect(),
                                    ),
                                    None => Expr::Var(target),
                                },
                                None => self.native_body(&name, params.as_deref(), body),
                            };
                            let body = match params {
                                Some(_) => body,
                                None => self.with_one_choice(&name, body),
                            };
                            self.classify_definition(&name, params.as_deref(), &body);
                            let is_zero_arg = params.is_none();
                            if is_zero_arg && name.ends_with("Spec") {
                                self.specification_names.push((name.clone(), name_span));
                                self.definitions.insert(name, body);
                                continue;
                            }
                            let is_init_name = is_zero_arg && Self::is_behavior_name(&name, "Init");
                            let is_next_name = is_zero_arg && Self::is_behavior_name(&name, "Next");

                            if is_init_name {
                                init = Some(body.clone());
                                self.definitions.insert(name, body);
                            } else if is_next_name {
                                next = Some(body.clone());
                                self.definitions.insert(name, body);
                            } else if is_zero_arg && Self::is_invariant_name(&name) {
                                invariants.push(body.clone());
                                invariant_names.push(Some(name.clone()));
                                self.definitions.insert(name, body);
                            } else if let Some(params) = params {
                                self.fn_definitions.insert(name, (params, body));
                            } else {
                                self.definitions.insert(name, body);
                            }
                        }
                    }
                }
                _ => {
                    let span = self.current_span();
                    let tok = self.peek().clone();
                    let mut err = ParseError::new(format!("unexpected {tok}"))
                        .with_span(span)
                        .with_context("definition or declaration", format!("{tok}"));
                    if matches!(tok, Token::And | Token::Or) {
                        err = err.with_help(
                            "conjunction/disjunction lists must have each `/\\` or `\\/` at the same column"
                        );
                    }
                    return Err(err);
                }
            }
        }

        self.define_requested_selections();

        if self.slash_defined
            && let Some(use_span) = self.integer_slash
        {
            return Err(ParseError::new(super::SLASH_OUT_OF_SCOPE).with_span(use_span));
        }

        if !self.operator_overrides.is_empty() {
            let rename = |expr: &Expr| self.rename_overridden(&[], expr).1;
            init = init.as_ref().map(rename);
            next = next.as_ref().map(rename);
            invariants = invariants.iter().map(rename).collect();
            let fn_definitions = self
                .fn_definitions
                .iter()
                .map(|(name, (params, body))| (name.clone(), self.rename_overridden(params, body)))
                .collect();
            let definitions = self
                .definitions
                .iter()
                .map(|(name, body)| {
                    (
                        name.clone(),
                        self.rename_overridden_in_definition(name, body),
                    )
                })
                .collect();
            let assumes = self.assumes.iter().map(rename).collect();
            let instances = self
                .instances
                .iter()
                .map(|instance| self.rename_overridden_in_instance(instance))
                .collect();
            self.fn_definitions = fn_definitions;
            self.definitions = definitions;
            self.assumes = assumes;
            self.instances = instances;
        }

        let captured = self.declare_enclosing_names();

        let mut all_defs: crate::eval::Definitions = self
            .fn_definitions
            .iter()
            .map(|(name, (params, body))| (name.clone(), (params.clone(), Arc::new(body.clone()))))
            .collect();
        for (name, expr) in &self.definitions {
            all_defs.insert(name.clone(), (vec![], std::sync::Arc::new(expr.clone())));
        }

        let nested = (!self.enclosing.modules.is_empty())
            .then(|| self.module_name.clone())
            .flatten()
            .map(|path| {
                Box::new(NestedScope {
                    path,
                    extends: self.enclosing.extends.clone(),
                    instances: self.enclosing.instances.clone(),
                    captured,
                    referred: self.enclosing.referred.clone(),
                })
            });

        let temporal = self.behavior_conjuncts();

        Ok(Spec {
            vars: self.variables.clone(),
            constants: self.constants.clone(),
            extends: self.extends.clone(),
            definitions: all_defs,
            assumes: self.assumes.clone(),
            assume_sites: self.assume_sites.clone(),
            instances: self.instances.clone(),
            init,
            next,
            invariants,
            invariant_names,
            fairness: temporal.fairness,
            quantified_fairness: temporal.quantified_fairness,
            liveness_properties: temporal.liveness_properties,
            safety_properties: Vec::new(),
            temporal_assumptions: Vec::new(),
            constant_substitutions: Vec::new(),
            constant_operators: self.constant_operators.clone(),
            operator_overrides: Default::default(),
            theorem_names: self.theorem_names.clone(),
            infix_symbols: self
                .user_infix_ops
                .iter()
                .cloned()
                .chain(
                    self.imported_constants
                        .iter()
                        .map(|name| crate::ast::imported_constant_key(name)),
                )
                .chain(
                    self.imported_candidates
                        .iter()
                        .map(|name| crate::ast::imported_candidate_key(name)),
                )
                .chain(
                    self.has_side_effect
                        .then(|| crate::ast::SIDE_EFFECT_KEY.into()),
                )
                .chain(
                    self.chooses_at_random
                        .then(|| crate::ast::RANDOM_KEY.into()),
                )
                .chain(
                    self.selected_operators
                        .iter()
                        .map(|name| crate::ast::selected_operator_key(name)),
                )
                .chain(
                    self.random_constants
                        .iter()
                        .map(|name| crate::ast::random_constant_key(name)),
                )
                .collect(),
            local_definitions: self.local_definitions.clone(),
            operator_arities: self.operator_arities.clone(),
            written_conjuncts: self.written_conjuncts.clone(),
            specification_names: self
                .specification_names
                .iter()
                .map(|(name, _)| name.clone())
                .collect(),
            selections: self.selection_requests.clone(),
            specification_init: None,
            definition_sites: self.definition_sites.clone(),
            written_names: self.written_names.clone(),
            nested,
            nested_modules: self.nested_modules.clone(),
            slash_uses: crate::ast::SlashUses {
                integer_division: self.integer_slash,
                defined: self.slash_defined,
            },
        })
    }

    /// Defines each requested subexpression name whose base the module defines,
    /// as [`Selection::name`]: a definition that fails with why SANY rejects the
    /// name when it does not select a subexpression.
    fn define_requested_selections(&mut self) {
        let requested: Vec<Selection> = self.requested_selections.iter().cloned().collect();
        for selection in requested {
            self.define_selection(&selection);
        }
    }

    /// Defines `selection` for a module nested here, or has the module around this one do so if
    /// that one defines its base.
    fn define_selection_for_nested(&mut self, selection: &Selection) {
        if self.is_defined_around(&selection.base) {
            self.refer_to_selection_around(selection.clone());
        } else {
            self.define_selection(selection);
        }
    }

    fn define_selection(&mut self, selection: &Selection) {
        let name = selection.name();
        if self.definitions.contains_key(&name) || self.fn_definitions.contains_key(&name) {
            return;
        }
        let Some(defined) = self.selection_definition(selection) else {
            return;
        };
        let (params, body) = match defined {
            Ok(defined) => defined,
            Err(error) => {
                let span = self
                    .definition_bodies
                    .get(&selection.base)
                    .and_then(|body| self.tokens.get(body.start))
                    .map_or(Span::empty(), |token| token.span);
                let label = format!("subexpression '{name}'");
                let body = self.unparsed(&name, &label, span, error);
                (Vec::new(), body)
            }
        };
        if params.is_empty() {
            self.definitions.insert(name, body);
        } else {
            self.fn_definitions.insert(name, (params, body));
        }
    }

    /// Whether `definition` is an `INSTANCE` of the module that an earlier one of the same name
    /// instances, with as many parameters. SANY warns about it and keeps the first one. After a
    /// definition that left a `LET` open, the earlier one can belong to that `LET`.
    fn repeats_an_instance(&self, definition: &Definition) -> bool {
        let Definition::Instance(repeated) = definition else {
            return false;
        };
        !self.left_let_open
            && self.instances.iter().any(|instance| {
                instance.alias == repeated.alias
                    && instance.module_name == repeated.module_name
                    && instance.params.len() == repeated.params.len()
            })
    }

    /// The error of a theorem or an assumption with the name of a definition of the module,
    /// the one the parser is at. Two theorems can have one name.
    fn check_theorem_name(&self, name: &Arc<str>) -> Result<()> {
        match self.definition_sites.contains_key(name) {
            true => self.check_defined_once(name, self.current_span()),
            false => Ok(()),
        }
    }

    /// The error of a definition of `name` when the module has defined or declared it, an
    /// infix operator by the symbol it was first written with or by a synonym of it. After a
    /// definition that did not parse and left a `LET` open, what looks like one of the module
    /// can belong to it, so a second one is no error there and replaces the first.
    fn check_defined_once(&self, name: &Arc<str>, span: Span) -> Result<()> {
        let first = match self.definition_sites.get(name) {
            Some(_) if self.left_let_open => return Ok(()),
            Some((line, column)) => format!("defined at line {line}, column {column}"),
            None if self.constants.contains(name) => "declared as a constant".to_string(),
            None if self.variables.contains(name) => "declared as a variable".to_string(),
            None if self.theorem_names.contains(name) || self.unread_theorems.contains(name) => {
                "the name of a theorem or an assumption".to_string()
            }
            None => return Ok(()),
        };
        let shown = name_shown(name);
        Err(
            ParseError::new(format!("multiple definitions of `{shown}`: it is {first}"))
                .with_span(span),
        )
    }

    fn parse_infix_definition(
        &mut self,
        lhs: Arc<str>,
        symbol: Arc<str>,
        column: u32,
    ) -> Result<Definition> {
        self.advance();
        let rhs = self.expect_ident()?;
        self.expect(Token::EqEq)?;
        let declared = self.instances.len();
        let start = self.pos;
        let body = self.parse_definition_body(column)?;
        let params = vec![lhs, rhs];
        self.bind_around(declared..self.instances.len(), &params);
        let written = DefinitionBody {
            params: params.clone(),
            start,
            end: self.pos,
        };
        self.definition_bodies.insert(symbol.clone(), written);
        Ok(Definition::Infix {
            symbol,
            params,
            body,
        })
    }

    /// `definition` with [`Self::own_scopes`] for the instances from `declared` on.
    fn owning_scopes(&mut self, definition: Definition, declared: usize) -> Definition {
        match definition {
            Definition::Infix {
                symbol,
                params,
                body,
            } => {
                let (params, body) = self.own_scopes(params, body, declared);
                Definition::Infix {
                    symbol,
                    params,
                    body,
                }
            }
            Definition::Function(body) => {
                Definition::Function(self.own_scopes(Vec::new(), body, declared).1)
            }
            Definition::Operator { params, body } => {
                let is_constant = params.is_none();
                let written = params.unwrap_or_default();
                let (params, body) = self.own_scopes(written, body, declared);
                let params = (!is_constant).then_some(params);
                Definition::Operator { params, body }
            }
            Definition::Instance(instance) => {
                Definition::Instance(self.own_scopes_of_instance(instance, declared))
            }
        }
    }

    /// `instance` with [`Self::own_scopes`] for its parameters and its `WITH` expressions.
    fn own_scopes_of_instance(&mut self, instance: InstanceDecl, declared: usize) -> InstanceDecl {
        if self.instances.len() == declared {
            return instance;
        }
        let module = self.module_name.clone().unwrap_or_default();
        let nothing = (&[][..], &Expr::TupleLit(Vec::new()));
        let mut scoped = self.instances.split_off(declared);
        scoped.push(instance);
        let (_, _, mut scoped, next) =
            crate::scopes::own_instance_scopes(&module, self.owned_names, nothing, &scoped);
        self.owned_names = next;
        let instance = scoped.remove(scoped.len() - 1);
        self.instances.append(&mut scoped);
        instance
    }

    /// The operator `params` `body` with a name of its own for each binder that an instance
    /// its `LET`s declare, one from `declared` on, can read
    /// ([`crate::scopes::own_instance_scopes`]).
    pub(super) fn own_scopes(
        &mut self,
        params: Vec<Arc<str>>,
        body: Expr,
        declared: usize,
    ) -> (Vec<Arc<str>>, Expr) {
        if self.instances.len() == declared {
            return (params, body);
        }
        let module = self.module_name.clone().unwrap_or_default();
        let (params, body, instances, next) = crate::scopes::own_instance_scopes(
            &module,
            self.owned_names,
            (&params, &body),
            &self.instances[declared..],
        );
        self.instances.splice(declared.., instances);
        self.owned_names = next;
        (params, body)
    }

    /// The definition a cfg `name <- target` substitution puts in place of `name`.
    fn replacement(&self, name: &Arc<str>) -> Option<Arc<str>> {
        self.override_here(name)
            .filter(|replaced| !replaced.names_for_root && replaced.home.is_some())
            .filter(|replaced| replaced.home == self.module_name)
            .map(|replaced| replaced.target.clone())
    }

    /// The body of the operator `name` with `params`: the native implementation
    /// when it is one TLC overrides in Java in a module named `TLCExt` or in a
    /// CommunityModules module (`Graphs`, `UndirectedGraphs`, `IOUtils`), `body`
    /// otherwise.
    fn native_body(&self, name: &str, params: Option<&[Arc<str>]>, body: Expr) -> Expr {
        let params = params.unwrap_or_default();
        let args = || params.iter().cloned().map(Expr::Var).collect();
        let module = self.module_name.as_deref().unwrap_or_default();
        match TlcExtOperator::of_definition(name, params.len()) {
            Some(operator) if module == "TLCExt" => Expr::TLCExt(operator, args()),
            _ => match CommunityOperator::of_definition(module, name, params.len()) {
                Some(operator) => Expr::Community(operator, args()),
                None => body,
            },
        }
    }

    fn parse_definition(&mut self, name: &Arc<str>, column: u32) -> Result<Definition> {
        if *self.peek() == Token::LBracket {
            self.advance();
            let binders = self.parse_function_binders()?;
            self.expect(Token::RBracket)?;
            self.expect(Token::EqEq)?;
            let declared = self.instances.len();
            let body = self.parse_definition_body(column)?;
            let body = self.function_of(binders, body, declared)?;
            return Ok(Definition::Function(body));
        }
        let params = if *self.peek() == Token::LParen {
            self.advance();
            let params = self.parse_operator_params()?;
            self.expect(Token::RParen)?;
            Some(params)
        } else {
            None
        };
        self.expect(Token::EqEq)?;
        if *self.peek() == Token::Instance {
            self.advance();
            let declared = self.instances.len();
            let params = params.unwrap_or_default();
            let inst = self.with_infix_params(&params.clone(), false, |parser| {
                parser.parse_instance(Some(name.clone()), params)
            })?;
            self.bind_around(declared..self.instances.len(), &inst.params);
            return Ok(Definition::Instance(inst));
        }
        let names = params.as_deref().unwrap_or_default();
        let start = self.pos;
        let declared = self.instances.len();
        let body =
            self.with_infix_params(names, false, |parser| parser.parse_definition_body(column))?;
        self.bind_around(declared..self.instances.len(), names);
        for instance in &self.instances[declared..] {
            let within = self.written_names.within.entry(instance.site);
            within.or_insert_with(|| name.clone());
        }
        self.definition_bodies.insert(
            name.clone(),
            DefinitionBody {
                params: params.clone().unwrap_or_default(),
                start,
                end: self.pos,
            },
        );
        if params.is_none() {
            let arguments = self.written_argument_count(start, self.pos, &body);
            self.operator_arities.insert(name.clone(), arguments);
            match self.written_conjunct_names(start, self.pos) {
                Some(names) if names.iter().any(|name| *name != WrittenConjunct::Other) => {
                    self.written_conjuncts.insert(name.clone(), names)
                }
                _ => self.written_conjuncts.remove(name),
            };
        }
        Ok(Definition::Operator { params, body })
    }

    /// The number of arguments SANY gives the operator applied at the top of the
    /// definition body held by the tokens from `start` to `end`, as written: a
    /// name is an application without arguments and a call has its own, before
    /// the parser inlines them; other operators keep their shape in `body`.
    /// `None` when the body is a `LET`, which is no operator application.
    fn written_argument_count(&self, start: usize, end: usize, body: &Expr) -> Option<usize> {
        let (start, end) = self.without_enclosing_parens(start, end);
        let token = |index: usize| self.tokens.get(index).map(|t| &t.value);
        let spans_to_end = |open: usize| self.closing_bracket(open) == Some(end - 1);
        match token(start) {
            _ if end <= start => Some(0),
            Some(Token::Ident(_)) if end - start == 1 => Some(0),
            Some(Token::Ident(_))
                if token(start + 1) == Some(&Token::LParen) && spans_to_end(start + 1) =>
            {
                Some(self.top_level_items(start + 2, end - 1))
            }
            Some(Token::LBrace | Token::LAngle)
                if spans_to_end(start) && !self.has_top_level(Token::Colon, start + 1, end - 1) =>
            {
                Some(self.top_level_items(start + 1, end - 1))
            }
            Some(Token::Let) => None,
            _ => Some(sany_argument_count(body)),
        }
    }

    /// How the conjuncts of the definition body held by the tokens from `start` to
    /// `end` are written, in order: as a name (of a definition, a constant or an
    /// instance's operator), possibly in parentheses, as `TRUE` or `FALSE`, or as a
    /// conjunction with such a name in it. TLC names a conjunct of a
    /// `SPECIFICATION` so, and the parser inlines the definitions those names
    /// stand for. A body that is no conjunction is its one conjunct. `None` when
    /// the conjuncts cannot be told from the tokens: a bulleted list continued by
    /// `\land` at the column of its bullets and then `/\` right of it, or `/\` outside
    /// brackets next to a looser operator.
    fn written_conjunct_names(&self, start: usize, end: usize) -> Option<Vec<WrittenConjunct>> {
        let closing = self.closing_brackets(start, end)?;
        let brackets = Brackets { start, closing };
        self.conjunct_names_within(start, end, &brackets)
    }

    fn conjunct_names_within(
        &self,
        start: usize,
        end: usize,
        brackets: &Brackets,
    ) -> Option<Vec<WrittenConjunct>> {
        let (start, end) = self.within_parens(start, end, brackets);
        let column = |index: usize| self.column_of(self.tokens[index].span.start);
        let is_whole_list = || {
            let after = self.list_end(start, end);
            after == end
                || self.tokens[after].value == Token::Land && column(after) == column(start)
        };
        let bullet =
            (self.tokens.get(start)?.value == Token::And && is_whole_list()).then(|| column(start));
        let mut separators = Vec::new();
        let mut loose = false;
        let mut continued = false;
        let mut next = start;
        while next < end {
            let index = next;
            next = brackets.closing(index).unwrap_or(index) + 1;
            if bullet.is_none() && self.starts_list(start, index) {
                next = self.list_end(index, end);
                continue;
            }
            match (&self.tokens[index].value, bullet) {
                (Token::And | Token::Land, Some(bullet)) if column(index) == bullet => {
                    continued |= self.tokens[index].value == Token::Land;
                    separators.push(index);
                }
                (Token::And | Token::Land, Some(_)) if continued => return None,
                (_, Some(bullet)) if column(index) <= bullet => return None,
                (Token::And | Token::Land, None) => separators.push(index),
                (
                    Token::Forall
                    | Token::Exists
                    | Token::Choose
                    | Token::Let
                    | Token::If
                    | Token::Case
                    | Token::LabelSep,
                    None,
                ) => break,
                (
                    Token::Or
                    | Token::Lor
                    | Token::Implies
                    | Token::Equiv
                    | Token::LeadsTo
                    | Token::ActionCompose,
                    None,
                ) => loose = true,
                _ => {}
            }
        }
        if loose && !separators.is_empty() {
            return None;
        }
        let item_starts = match bullet {
            Some(_) => separators.iter().map(|separator| separator + 1).collect(),
            None => std::iter::once(start)
                .chain(separators.iter().map(|separator| separator + 1))
                .collect::<Vec<_>>(),
        };
        let item_ends = match bullet {
            Some(_) => separators.iter().skip(1).copied().chain([end]).collect(),
            None => separators.iter().copied().chain([end]).collect::<Vec<_>>(),
        };
        let is_whole = bullet.is_none() && separators.is_empty();
        item_starts
            .into_iter()
            .zip(item_ends)
            .map(|(from, to)| {
                let (from, to) = self.within_parens(from, to, brackets);
                match self.written_name(from, to) {
                    Some(name) => Some(WrittenConjunct::Name(name)),
                    None if from >= to => None,
                    None if is_whole => Some(WrittenConjunct::Other),
                    None => Some(self.nested_conjunct(from, to, brackets)),
                }
            })
            .collect()
    }

    /// Whether the `/\` or `\/` at `index` is the first bullet of a list in the expression
    /// that begins at `start`: nothing, or an operator that wants an operand, is before it.
    fn starts_list(&self, start: usize, index: usize) -> bool {
        matches!(self.tokens[index].value, Token::And | Token::Or)
            && (index == start
                || matches!(
                    self.tokens[index - 1].value,
                    Token::And
                        | Token::Land
                        | Token::Or
                        | Token::Lor
                        | Token::Implies
                        | Token::Equiv
                        | Token::Eq
                        | Token::Neq
                        | Token::In
                        | Token::NotIn
                        | Token::CustomOp(_)
                        | Token::Not
                        | Token::Always
                        | Token::Eventually
                        | Token::Enabled
                ))
    }

    /// The conjunct held by the tokens from `start` to `end`, which is no name.
    fn nested_conjunct(&self, start: usize, end: usize, brackets: &Brackets) -> WrittenConjunct {
        match self.conjunct_names_within(start, end, brackets) {
            Some(names) if names.iter().any(|name| *name != WrittenConjunct::Other) => {
                WrittenConjunct::Conjunction(names)
            }
            Some(_) => WrittenConjunct::Other,
            None => WrittenConjunct::Conjunction(Vec::new()),
        }
    }

    /// The name, `TRUE` or `FALSE` the tokens from `start` to `end` are, if they are one.
    fn written_name(&self, start: usize, end: usize) -> Option<Arc<str>> {
        let (last, instances) = self.tokens.get(start..end)?.split_last()?;
        let qualifier = instances
            .chunks(2)
            .map(|part| match part {
                [
                    Spanned {
                        value: Token::Ident(instance),
                        ..
                    },
                    Spanned {
                        value: Token::Bang, ..
                    },
                ] => Some(format!("{instance}!")),
                _ => None,
            })
            .collect::<Option<String>>()?;
        match &last.value {
            Token::Ident(name) if qualifier.is_empty() => Some(name.clone()),
            Token::Ident(name) => Some(format!("{qualifier}{name}").into()),
            Token::True if qualifier.is_empty() => Some(Arc::from("TRUE")),
            Token::False if qualifier.is_empty() => Some(Arc::from("FALSE")),
            _ => None,
        }
    }

    /// `start` and `end` without the parentheses around all tokens between them.
    fn within_parens(&self, start: usize, end: usize, brackets: &Brackets) -> (usize, usize) {
        let mut bounds = (start, end);
        while bounds.1 > bounds.0 + 1
            && self.tokens[bounds.0].value == Token::LParen
            && brackets.closing(bounds.0) == Some(bounds.1 - 1)
        {
            bounds = (bounds.0 + 1, bounds.1 - 1);
        }
        bounds
    }

    /// For each token from `start` to `end`, the position of the bracket closing it when
    /// it opens one, or `None` when the brackets do not match up.
    fn closing_brackets(&self, start: usize, end: usize) -> Option<Vec<Option<usize>>> {
        let mut closing = vec![None; end.checked_sub(start)?];
        let mut open = Vec::new();
        for (offset, token) in self.tokens.get(start..end)?.iter().enumerate() {
            match token.value {
                Token::LParen | Token::LBrace | Token::LBracket | Token::LAngle => {
                    open.push(offset)
                }
                Token::RParen | Token::RBrace | Token::RBracket | Token::RAngle => {
                    closing[open.pop()?] = Some(start + offset)
                }
                _ => {}
            }
        }
        Some(closing)
    }

    fn without_enclosing_parens(&self, start: usize, end: usize) -> (usize, usize) {
        let mut bounds = (start, end);
        while bounds.1 > bounds.0 + 1
            && self.tokens.get(bounds.0).map(|t| &t.value) == Some(&Token::LParen)
            && self.closing_bracket(bounds.0) == Some(bounds.1 - 1)
        {
            bounds = (bounds.0 + 1, bounds.1 - 1);
        }
        bounds
    }

    /// The position of the bracket closing the one at `open`.
    pub(super) fn closing_bracket(&self, open: usize) -> Option<usize> {
        let mut depth = 0usize;
        for (index, token) in self.tokens.iter().enumerate().skip(open) {
            match token.value {
                Token::LParen | Token::LBrace | Token::LBracket | Token::LAngle => depth += 1,
                Token::RParen | Token::RBrace | Token::RBracket | Token::RAngle => {
                    depth = depth.checked_sub(1)?;
                    if depth == 0 {
                        return Some(index);
                    }
                }
                _ => {}
            }
        }
        None
    }

    pub(super) fn has_top_level(&self, wanted: Token, start: usize, end: usize) -> bool {
        self.top_level_tokens(start, end)
            .any(|token| *token == wanted)
    }

    /// The number of comma-separated items from `start` to `end`. A comma
    /// between a quantifier, `CHOOSE` or `LAMBDA` and its `:` separates the names
    /// it binds (`\A a, b \in S : P`), not items.
    pub(super) fn top_level_items(&self, start: usize, end: usize) -> usize {
        match end > start {
            true => {
                1 + self
                    .top_level_tokens(start, end)
                    .scan(0usize, |open_binders, token| {
                        let separates = *open_binders == 0 && *token == Token::Comma;
                        match token {
                            Token::Forall | Token::Exists | Token::Choose | Token::Lambda => {
                                *open_binders += 1
                            }
                            Token::CustomOp(name) if matches!(name.as_ref(), "\\AA" | "\\EE") => {
                                *open_binders += 1
                            }
                            Token::Colon => *open_binders = open_binders.saturating_sub(1),
                            _ => {}
                        }
                        Some(separates)
                    })
                    .filter(|separates| *separates)
                    .count()
            }
            false => 0,
        }
    }

    /// The tokens from `start` to `end` outside any bracket opened there.
    fn top_level_tokens(&self, start: usize, end: usize) -> impl Iterator<Item = &Token> {
        self.tokens[start..end]
            .iter()
            .scan(0usize, |depth, token| {
                let outside = *depth == 0;
                match token.value {
                    Token::LParen | Token::LBrace | Token::LBracket | Token::LAngle => *depth += 1,
                    Token::RParen | Token::RBrace | Token::RBracket | Token::RAngle => {
                        *depth = depth.saturating_sub(1)
                    }
                    _ => {}
                }
                Some((outside, &token.value))
            })
            .filter(|(outside, token)| {
                *outside
                    && !matches!(
                        token,
                        Token::LParen | Token::LBrace | Token::LBracket | Token::LAngle
                    )
            })
            .map(|(_, token)| token)
    }

    pub(super) fn parse_operator_params(&mut self) -> Result<Vec<Arc<str>>> {
        let mut params = Vec::new();
        loop {
            match self.infix_param() {
                Some(symbol) => {
                    self.pos += 3;
                    params.push(symbol);
                }
                None => params.push(self.parse_param()?),
            }
            if *self.peek() != Token::Comma {
                return Ok(params);
            }
            self.advance();
        }
    }

    /// The symbol of `_ \op _` at the current token.
    pub(super) fn infix_param(&self) -> Option<Arc<str>> {
        let symbol = Self::infix_op_name(self.peek_n(1))?;
        (*self.peek() == Token::Underscore && *self.peek_n(2) == Token::Underscore)
            .then_some(symbol)
    }

    /// A definition's body, which must end where the next definition or
    /// declaration starts, possibly after separators the top level skips: a body
    /// the expression parser stops inside, at a token right of `column`, the
    /// definition's own, is a failure of this definition. A token at or left of
    /// `column` starts the next unit, and the top level reports it when it is not one.
    fn parse_definition_body(&mut self, column: u32) -> Result<Expr> {
        let body = self.parse_expr()?;
        let end = self.pos;
        while Self::is_separator(self.peek()) {
            self.advance();
        }
        let ends_at_unit =
            self.at_unit_start() || self.column_of(self.current_span().start) <= column;
        self.pos = end;
        if ends_at_unit {
            return Ok(body);
        }
        let tok = self.peek().clone();
        Err(ParseError::new(format!("unexpected {tok}")).with_span(self.current_span()))
    }

    /// The body standing in for the definition `name` that failed with `error`.
    fn unparsed(
        &mut self,
        name: &Arc<str>,
        label: &str,
        name_span: Span,
        error: ParseError,
    ) -> Expr {
        let span = error.span.unwrap_or(name_span);
        let (line, column) = self.source.line_char_col(span.start);
        let message = error.to_string();
        if self.first_definition_error.is_none() {
            self.first_definition_error = Some(
                ParseError::new(format!("failed to parse {label}: {message}")).with_span(span),
            );
        }
        self.warnings.push(crate::span::Spanned::new(
            format!("failed to parse {label}: {message}"),
            span,
        ));
        Expr::Unparsed(Arc::new(UnparsedDefinition {
            name: name.clone(),
            file: None,
            line,
            column,
            message,
        }))
    }

    /// The definition that failed with `error`, with a body that fails with it, and
    /// the position moved past its text.
    fn recover_definition(
        &mut self,
        name: &Arc<str>,
        name_pos: usize,
        name_span: Span,
        infix: Option<(Arc<str>, Arc<str>)>,
        error: ParseError,
    ) -> Definition {
        self.pos = name_pos + 1;
        let definition = match infix {
            Some((symbol, rhs)) => {
                let shown: Arc<str> = name_shown(&symbol).into();
                let label = format!("infix operator '{shown}'");
                let body = self.unparsed(&shown, &label, name_span, error);
                let params = vec![name.clone(), rhs];
                Definition::Infix {
                    symbol,
                    params,
                    body,
                }
            }
            None => {
                let label = format!("operator '{name}'");
                let body = self.unparsed(name, &label, name_span, error);
                let params = self.header_params();
                Definition::Operator { params, body }
            }
        };
        self.pos = name_pos + 1;
        self.skip_failed_definition(self.column_of(name_span.start));
        definition
    }

    /// The parameters of the definition header at the current position, the token
    /// after its name, when it has them: the names between its parentheses, read
    /// without requiring them to be well formed.
    fn header_params(&mut self) -> Option<Vec<Arc<str>>> {
        if *self.peek() != Token::LParen {
            return None;
        }
        self.advance();
        let mut params = Vec::new();
        while !matches!(self.peek(), Token::RParen | Token::EqEq | Token::Eof) {
            if let Some(symbol) = self.infix_param() {
                self.pos += 3;
                params.push(symbol);
                continue;
            }
            match self.advance() {
                Token::Ident(param) => params.push(param),
                Token::Underscore => params.push("_".into()),
                _ => {}
            }
        }
        Some(params)
    }

    /// The temporal conjuncts of the definition that is the behavior when no cfg
    /// defines one, as written: `Spec`, or else the only definition whose name ends in
    /// `Spec`. [`crate::config::read_module_specifications`] reads them again through
    /// the operators they name.
    fn behavior_conjuncts(&mut self) -> BehaviorConjuncts {
        let mut conjuncts = BehaviorConjuncts::default();
        let chosen = self
            .specification_names
            .iter()
            .rfind(|(name, _)| name.as_ref() == "Spec")
            .or(match self.specification_names.as_slice() {
                [only] => Some(only),
                _ => None,
            });
        let Some((name, span)) = chosen else {
            return conjuncts;
        };
        let Some(body) = self.definitions.get(name) else {
            return conjuncts;
        };
        let mut liveness = Vec::new();
        let mut warnings = Vec::new();
        crate::ast::collect_temporal(
            body,
            &mut conjuncts.fairness,
            &mut liveness,
            &mut conjuncts.quantified_fairness,
            &mut warnings,
        );
        conjuncts.liveness_properties = liveness
            .into_iter()
            .map(|formula| LivenessProperty {
                name: name.clone(),
                formula,
                from_specification: true,
            })
            .collect();
        self.warnings.extend(
            warnings
                .into_iter()
                .map(|warning| crate::span::Spanned::new(warning, *span)),
        );
        conjuncts
    }

    /// The names a `VARIABLES` (`variables` true) or `CONSTANTS` declaration adds.
    /// A module may declare its variables and constants over several statements. As
    /// in SANY, declaring a name again with the same kind is a warning and the name is
    /// declared once, while a name that is both a variable and a constant is an error.
    fn record_declaration(&mut self, name: &Arc<str>, span: Span) {
        let site = self.source.line_char_col(span.start);
        let declarations = &mut self.written_names.declarations;
        declarations.entry(name.clone()).or_insert(site);
    }

    fn parse_declared_names(&mut self, variables: bool) -> Result<Vec<Arc<str>>> {
        let mut names: Vec<Arc<str>> = Vec::new();
        loop {
            let span = self.current_span();
            let name = match self.infix_param().filter(|_| !variables) {
                Some(symbol) => {
                    self.pos += 3;
                    self.user_infix_ops.insert(symbol.clone());
                    symbol
                }
                None => {
                    let (name, arity) = self.parse_declared_param()?;
                    if !variables && arity > 0 {
                        self.constant_operators.insert(name.clone(), arity);
                    }
                    name
                }
            };
            if self.definition_sites.contains_key(&name) {
                self.check_defined_once(&name, span)?;
            }
            let (same_kind, other_kind) = if variables {
                (
                    self.variables.contains(&name),
                    self.constants.contains(&name),
                )
            } else {
                (
                    self.constants.contains(&name),
                    self.variables.contains(&name),
                )
            };
            if other_kind {
                return Err(ParseError::new(format!(
                    "`{name}` is declared both as a CONSTANT and as a VARIABLE"
                ))
                .with_span(span));
            }
            if same_kind || names.contains(&name) {
                self.warnings.push(crate::span::Spanned::new(
                    format!(
                        "multiple declarations of `{}`; it is declared once",
                        name_shown(&name)
                    ),
                    span,
                ));
            } else {
                self.record_declaration(&name, span);
                names.push(name);
            }
            if *self.peek() != Token::Comma {
                return Ok(names);
            }
            self.advance();
        }
    }

    fn parse_var_list(&mut self) -> Result<Vec<Arc<str>>> {
        let mut vars = Vec::new();
        vars.push(self.parse_param()?);
        while *self.peek() == Token::Comma {
            self.advance();
            vars.push(self.parse_param()?);
        }
        Ok(vars)
    }

    fn parse_param(&mut self) -> Result<Arc<str>> {
        self.parse_declared_param().map(|(name, _)| name)
    }

    /// A declared name and the number of arguments it takes: `F(_, _)` takes two,
    /// `x` and `_` none.
    fn parse_declared_param(&mut self) -> Result<(Arc<str>, usize)> {
        let span = self.current_span();
        match self.peek() {
            Token::Ident(name) => {
                let name = name.clone();
                self.advance();
                let mut arity = 0;
                if *self.peek() == Token::LParen {
                    self.advance();
                    loop {
                        self.expect(Token::Underscore)?;
                        arity += 1;
                        if *self.peek() != Token::Comma {
                            break;
                        }
                        self.advance();
                    }
                    self.expect(Token::RParen)?;
                }
                Ok((name, arity))
            }
            other => Err(ParseError::new(format!("unexpected {other}"))
                .with_span(span)
                .with_context("identifier", format!("{other}"))),
        }
    }
}

/// The number of arguments SANY gives the operator `expr` applies, for an
/// expression written with an operator symbol or keyword: a quantifier, set
/// constructor or `CHOOSE` takes its body as its one argument, a `CASE` one per
/// arm, an `EXCEPT` the function and one per update. A `LET` the parser made
/// from an inlined user-defined infix operator takes one per bound argument.
pub(crate) fn sany_argument_count(expr: &Expr) -> usize {
    match expr {
        Expr::Lit(crate::ast::Value::Set(elements)) => elements.len(),
        Expr::Lit(_)
        | Expr::Unparsed(_)
        | Expr::Var(_)
        | Expr::Prime(_)
        | Expr::OldValue
        | Expr::Unbounded(..)
        | Expr::JavaTime
        | Expr::SystemTime
        | Expr::Any
        | Expr::EmptyBag => 0,
        Expr::Not(_)
        | Expr::Neg(_)
        | Expr::TransitiveClosure(_)
        | Expr::ReflexiveTransitiveClosure(_)
        | Expr::Powerset(_)
        | Expr::Cardinality(_)
        | Expr::IsFiniteSet(_)
        | Expr::BigUnion(_)
        | Expr::Domain(_)
        | Expr::Len(_)
        | Expr::Head(_)
        | Expr::Tail(_)
        | Expr::SeqSet(_)
        | Expr::PrintT(_)
        | Expr::Permutations(_)
        | Expr::TLCToString(_)
        | Expr::RandomElement(_)
        | Expr::TLCGet(_)
        | Expr::TLCEval(_)
        | Expr::IsABag(_)
        | Expr::BagToSet(_)
        | Expr::SetToBag(_)
        | Expr::BagUnion(_)
        | Expr::SubBag(_)
        | Expr::BagCardinality(_)
        | Expr::Always(_)
        | Expr::Eventually(_)
        | Expr::EnabledOp(_)
        | Expr::InstanceEnabled(..)
        | Expr::Unchanged(_)
        | Expr::SetFilter(..)
        | Expr::SetMap(..)
        | Expr::Exists(..)
        | Expr::Forall(..)
        | Expr::Choose(..)
        | Expr::ChooseUnbounded(..)
        | Expr::FnDef(..)
        | Expr::Lambda(..)
        | Expr::LabeledAction(..)
        | Expr::ReplacedConstant(..) => 1,
        Expr::RandomConstant(_, _, body) => sany_argument_count(body),
        Expr::And(..)
        | Expr::Or(..)
        | Expr::Implies(..)
        | Expr::Equiv(..)
        | Expr::Eq(..)
        | Expr::Neq(..)
        | Expr::In(..)
        | Expr::NotIn(..)
        | Expr::Add(..)
        | Expr::Sub(..)
        | Expr::Mul(..)
        | Expr::Div(..)
        | Expr::Mod(..)
        | Expr::Exp(..)
        | Expr::BitwiseAnd(..)
        | Expr::ActionCompose(..)
        | Expr::Lt(..)
        | Expr::Le(..)
        | Expr::Gt(..)
        | Expr::Ge(..)
        | Expr::SetRange(..)
        | Expr::Union(..)
        | Expr::Intersect(..)
        | Expr::SetMinus(..)
        | Expr::Subset(..)
        | Expr::FnApp(..)
        | Expr::FnMerge(..)
        | Expr::SingleFn(..)
        | Expr::CustomOp(..)
        | Expr::FunctionSet(..)
        | Expr::RecordAccess(..)
        | Expr::TupleAccess(..)
        | Expr::MatchesTuple(..)
        | Expr::Append(..)
        | Expr::Concat(..)
        | Expr::SelectSeq(..)
        | Expr::Print(..)
        | Expr::Assert(..)
        | Expr::SortSeq(..)
        | Expr::TLCSet(..)
        | Expr::BagIn(..)
        | Expr::BagAdd(..)
        | Expr::BagSub(..)
        | Expr::SqSubseteq(..)
        | Expr::BagOfAll(..)
        | Expr::CopiesIn(..)
        | Expr::LeadsTo(..)
        | Expr::WeakFairness(..)
        | Expr::StrongFairness(..)
        | Expr::BoxAction(..)
        | Expr::DiamondAction(..) => 2,
        Expr::SubSeq(..) | Expr::If(..) => 3,
        Expr::TLCExt(_, args) | Expr::Community(_, args) => args.len(),
        Expr::SetEnum(items) | Expr::TupleLit(items) | Expr::Cartesian(items) => items.len(),
        Expr::RecordLit(fields) | Expr::RecordSet(fields) => fields.len(),
        Expr::Case(arms) => arms.len(),
        Expr::FnCall(_, args) | Expr::QualifiedCall(_, _, args) => args.len(),
        Expr::Except(_, updates) => 1 + updates.len(),
        Expr::Let(_, _, body) => {
            1 + match body.as_ref() {
                Expr::Let(..) => sany_argument_count(body),
                _ => 0,
            }
        }
    }
}
