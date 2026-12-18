use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::ast::{Expr, FairnessConstraint, InstanceDecl, LivenessProperty};
use crate::lexer::{Lexer, Token};
use crate::source::Source;
use crate::span::{Span, Spanned};

use super::error::{ParseError, Result};

pub struct Parser {
    pub(super) unclosed_module: Option<ParseError>,
    pub(super) first_definition_error: Option<ParseError>,
    pub(super) tokens: Vec<Spanned<Token>>,
    pub(super) pos: usize,
    pub(super) paren_depth: u32,
    pub(super) definitions: BTreeMap<Arc<str>, Expr>,
    pub(super) fn_definitions: BTreeMap<Arc<str>, (Vec<Arc<str>>, Expr)>,
    pub(super) recursive_names: BTreeSet<Arc<str>>,
    pub(super) function_names: BTreeSet<Arc<str>>,
    pub(super) variables: Vec<Arc<str>>,
    pub(super) constants: Vec<Arc<str>>,
    pub(super) extends: Vec<Arc<str>>,
    pub(super) assumes: Vec<Expr>,
    pub(super) instances: Vec<InstanceDecl>,
    pub(super) fairness: Vec<FairnessConstraint>,
    pub(super) liveness_properties: Vec<LivenessProperty>,
    pub(super) quantified_fairness: Vec<(Arc<str>, Expr, Expr)>,
    pub(super) warnings: Vec<Spanned<String>>,
    pub(super) fresh_counter: u64,
    /// The source text with its precomputed line-start index, so `line_of` and
    /// `column_of` resolve a byte offset by binary search instead of rescanning
    /// from the start on every token — the difference between O(n) and O(n²)
    /// parsing over a large module.
    pub(super) source: Source,
    /// Names bound by an enclosing `LET`. An operator reference whose name is in
    /// scope here must not be inlined from the top-level definitions — the local
    /// `LET` binding shadows it, and inlining would use the wrong (top-level) body.
    pub(super) let_scope: Vec<Arc<str>>,
    /// The `LET` instances in scope: the name each is written by, its alias,
    /// and the [`Self::enabled_depth`] its `LET` is at.
    pub(super) let_instances: Vec<(Arc<str>, Arc<str>, usize)>,
    /// How many `ENABLED` operands enclose the expression being parsed.
    pub(super) enabled_depth: usize,
    pub(super) let_arities: Vec<(Arc<str>, usize)>,
    pub(super) call_arguments: Option<(usize, usize)>,
    /// Bullet columns of the junction lists whose items are currently being
    /// parsed, innermost last. A token at or left of the innermost column ends the
    /// current item, so a nested expression — a `LET` body, an `IF` branch, an
    /// implication — stops there instead of swallowing the next bullet of an
    /// enclosing list or the operator the list is an operand of. Alignment does not
    /// apply inside parentheses: the stack is kept there, and readers check
    /// `paren_depth` before using it.
    pub(super) list_col_stack: Vec<u32>,
    /// The first `/` parsed as integer division, which carries the spec's one
    /// warning for it. With [`Self::slash_defined`] it is an error instead, as a
    /// use of `/` where no definition of it is in scope.
    pub(super) integer_slash: Option<Span>,
    /// Whether the text defines `/` anywhere, in a module, a nested module or a
    /// `LET`: `/` is integer division only in a spec that never defines it.
    pub(super) slash_defined: bool,
    /// Where the nested modules open and close, from the lexer, and how many of
    /// those bounds the parser has passed.
    pub(super) nested_module_bounds: Vec<crate::lexer::NestedModuleBound>,
    /// The modules nested in the outermost one: their definitions are read with
    /// the text around them, so an `INSTANCE` or `EXTENDS` of one names no
    /// module file, nor a module tla-rs ships.
    pub(super) nested_module_names: BTreeSet<Arc<str>>,
    pub(super) passed_module_bounds: usize,
    /// For each nested module being parsed, whether `/` was in scope in the
    /// module around it, restored when it closes, so its own `/` does not leak.
    pub(super) enclosing_slash_scopes: Vec<bool>,
    /// Canonical names of infix operators the module defines itself (e.g. `oplus`
    /// from `a \oplus b == ...`). A use of such a symbol resolves to the user
    /// definition instead of the built-in, shadowing it within the module.
    pub(super) user_infix_ops: BTreeSet<Arc<str>>,
    pub(super) local_infix_ops: BTreeSet<Arc<str>>,
    pub(super) defined_infix_ops: BTreeSet<Arc<str>>,
    pub(super) infix_params: BTreeSet<Arc<str>>,
    pub(super) infix_constants: BTreeSet<Arc<str>>,
    /// The constants declared with parameters (`CONSTANT F(_, _)`) and how many
    /// arguments each takes.
    pub(super) constant_operators: BTreeMap<Arc<str>, usize>,
    /// The cfg's `Op <- Def` substitutions of operators. A use of `Op` that refers
    /// to the overridden definition is left as a call of `Op`, not inlined, and
    /// renamed to `Def` once the module is parsed, where it is not bound.
    pub(super) operator_overrides: super::OperatorOverrides,
    pub(super) theorem_names: std::collections::BTreeSet<Arc<str>>,
    /// The name in the module's `MODULE` header.
    pub(super) module_name: Option<Arc<str>>,
    pub(super) operator_segments: Vec<super::precedence::OperatorSegment>,
    pub(super) operator_arities: BTreeMap<Arc<str>, Option<usize>>,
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

    /// Renames every unbound use of an operator the cfg replaces in this module to
    /// its replacement.
    pub(super) fn rename_overridden(&self, expr: &Expr, params: &[Arc<str>]) -> Expr {
        let renames: Vec<(Arc<str>, Expr)> = self
            .operator_overrides
            .keys()
            .filter(|name| !params.contains(name))
            .filter_map(|name| {
                self.override_here(name)
                    .map(|replaced| (name.clone(), Expr::Var(replaced.target.clone())))
            })
            .collect();
        if renames.is_empty() {
            expr.clone()
        } else {
            crate::substitution::substitute_expr(expr, &renames)
        }
    }

    pub fn new(input: &str) -> Result<Self> {
        let mut lexer = Lexer::new(input);
        let tokens = lexer.tokenize_spanned()?;
        Ok(Self {
            unclosed_module: lexer.unclosed_module().map(ParseError::from),
            first_definition_error: None,
            tokens,
            pos: 0,
            source: Source::new("", input),
            paren_depth: 0,
            definitions: BTreeMap::new(),
            fn_definitions: BTreeMap::new(),
            recursive_names: BTreeSet::new(),
            function_names: BTreeSet::new(),
            variables: Vec::new(),
            constants: Vec::new(),
            extends: Vec::new(),
            assumes: Vec::new(),
            instances: Vec::new(),
            fairness: Vec::new(),
            liveness_properties: Vec::new(),
            quantified_fairness: Vec::new(),
            warnings: Vec::new(),
            fresh_counter: 0,
            let_scope: Vec::new(),
            let_instances: Vec::new(),
            enabled_depth: 0,
            let_arities: Vec::new(),
            call_arguments: None,
            list_col_stack: Vec::new(),
            integer_slash: None,
            slash_defined: false,
            nested_module_bounds: lexer.nested_module_bounds().to_vec(),
            nested_module_names: lexer.nested_module_names().clone(),
            passed_module_bounds: 0,
            enclosing_slash_scopes: Vec::new(),
            user_infix_ops: BTreeSet::new(),
            local_infix_ops: BTreeSet::new(),
            defined_infix_ops: BTreeSet::new(),
            infix_params: BTreeSet::new(),
            infix_constants: BTreeSet::new(),
            constant_operators: BTreeMap::new(),
            operator_overrides: BTreeMap::new(),
            theorem_names: std::collections::BTreeSet::new(),
            module_name: super::module_name(input),
            operator_segments: Vec::new(),
            operator_arities: BTreeMap::new(),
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
        let module = self.module_name.as_deref().unwrap_or_default();
        format!("{name}@{module}@{n}").into()
    }

    pub(super) fn let_instance_alias(&self, name: &str) -> Option<Arc<str>> {
        self.let_instances
            .iter()
            .find(|(local, ..)| local.as_ref() == name)
            .map(|(_, alias, _)| alias.clone())
    }

    /// The alias a use of the `LET` instance `name` refers to. Inside an
    /// `ENABLED` the `LET` encloses, TLC evaluates the instance before
    /// `ENABLED`, so such a use refers to a copy of the instance under
    /// [`crate::ast::evaluated_let_instance_alias`], which `ENABLED` written in
    /// an instanced module does not abstract.
    pub(super) fn let_instance_reference(&mut self, name: &str) -> Option<Arc<str>> {
        let (alias, depth) = self
            .let_instances
            .iter()
            .find(|(local, ..)| local.as_ref() == name)
            .map(|(_, alias, depth)| (alias.clone(), *depth))?;
        if self.enabled_depth <= depth {
            return Some(alias);
        }
        let evaluated = crate::ast::evaluated_let_instance_alias(&alias);
        let declared =
            |instance: &InstanceDecl, alias: &Arc<str>| instance.alias.as_ref() == Some(alias);
        if !self
            .instances
            .iter()
            .any(|instance| declared(instance, &evaluated))
        {
            let copy = self
                .instances
                .iter()
                .find(|instance| declared(instance, &alias))
                .map(|instance| InstanceDecl {
                    alias: Some(evaluated.clone()),
                    ..instance.clone()
                });
            self.instances.extend(copy);
        }
        Some(evaluated)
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

    pub(super) fn line_of(&self, byte_offset: u32) -> u32 {
        self.source.line_col(byte_offset).0 as u32 - 1
    }

    pub(super) fn current_column(&self) -> u32 {
        self.column_of(self.current_span().start)
    }

    pub(super) fn current_line(&self) -> u32 {
        self.line_of(self.current_span().start)
    }

    pub(super) fn col_mismatch(&self, list_col: u32, list_line: u32) -> bool {
        if self.paren_depth > 0 {
            return false;
        }
        self.current_line() != list_line && self.current_column() != list_col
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
    /// opened, after a proof step's `DEFINE` or right after a step label
    /// (`<1> P(b) == ...`, also on the label's next line) is local to it, as is a `CONSTANT` or `VARIABLE`
    /// declared by an `ASSUME` (`ASSUME NEW CONSTANT c, VARIABLE v PROVE ...`).
    pub(super) fn skip_to_next_definition(&mut self) {
        let mut open_lets = 0usize;
        let mut defining = false;
        loop {
            let after_step = self
                .pos
                .checked_sub(1)
                .is_some_and(|label| self.is_step_label(label));
            let proof_local =
                (open_lets > 0 || defining || after_step) && matches!(self.peek(), Token::Ident(_));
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

    /// Skips the rest of a definition that did not parse, from the token after its
    /// name. While a `LET` the failed body opened is open, what starts right of
    /// `column`, the failed definition's own, belongs to it; a unit at or left of it
    /// ends the skip even then (a body whose `IN` is missing).
    pub(super) fn skip_failed_definition(&mut self, column: u32) {
        while !matches!(self.peek(), Token::EqEq | Token::Eof) {
            self.advance();
        }
        self.advance();
        if *self.peek() == Token::Instance {
            self.advance();
        }
        let mut open_lets = 0usize;
        loop {
            let belongs_to_body =
                open_lets > 0 && self.column_of(self.current_span().start) > column;
            if *self.peek() == Token::Eof || (self.at_unit_start() && !belongs_to_body) {
                return;
            }
            match self.advance() {
                Token::Let => open_lets += 1,
                Token::Def => open_lets = open_lets.saturating_sub(1),
                _ => {}
            }
        }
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

    /// Whether the token at `index` is the label that starts a proof step: the
    /// first token of its line, not a step named in a `BY`, `USE` or `HIDE` list
    /// (`BY <1>2,` then `<1>3` on the next line).
    fn is_step_label(&self, index: usize) -> bool {
        let Some(step) = self.tokens.get(index) else {
            return false;
        };
        let previous = index
            .checked_sub(1)
            .and_then(|previous| self.tokens.get(previous));
        let line = self.line_of(step.span.start);
        step.value == Token::ProofStep
            && !self.lists_steps(index)
            && previous.is_none_or(|previous| self.line_of(previous.span.end) != line)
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
            | Token::Theorem
            | Token::Recursive
            | Token::Local
            | Token::Instance
            | Token::Lemma
            | Token::ProofStep
            | Token::By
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
