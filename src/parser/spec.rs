use std::sync::Arc;

use crate::ast::{
    Expr, FairnessConstraint, InstanceDecl, LivenessProperty, Spec, UnparsedDefinition,
};
use crate::lexer::Token;
use crate::span::Span;

use super::error::{ParseError, Result};
use super::lexing::Parser;

enum Definition {
    Operator {
        params: Option<Vec<Arc<str>>>,
        body: Expr,
    },
    Infix {
        symbol: Arc<str>,
        rhs: Arc<str>,
        body: Expr,
    },
    Instance(InstanceDecl),
    Function(Expr),
}

impl Parser {
    pub(super) fn infix_op_name(tok: &Token) -> Option<Arc<str>> {
        match tok {
            Token::CustomOp(n) => Some(n.clone()),
            Token::BagAdd => Some(Arc::from("oplus")),
            Token::BagSub => Some(Arc::from("ominus")),
            Token::Concat => Some(Arc::from("o")),
            Token::ColonGt => Some(Arc::from(":>")),
            Token::AtAt => Some(Arc::from("@@")),
            _ => None,
        }
    }

    pub fn parse_spec(&mut self) -> Result<Spec> {
        let mut vars = Vec::new();
        let mut init = None;
        let mut next = None;
        let mut invariants = Vec::new();
        let mut invariant_names = Vec::new();

        while *self.peek() != Token::Eof {
            self.paren_depth = 0;
            self.list_col_stack.clear();
            self.let_scope.clear();
            self.let_instances.clear();
            match self.peek() {
                Token::Module => {
                    self.advance();
                    let name = self.expect_ident()?;
                    self.module_name.get_or_insert(name);
                }
                Token::Extends => {
                    self.advance();
                    let modules = self.parse_var_list()?;
                    self.extends.extend(modules);
                }
                Token::Variables => {
                    self.advance();
                    let declared = self.parse_declared_names(&vars, true)?;
                    self.forget_theorems(&declared);
                    vars.extend(declared);
                }
                Token::Constants => {
                    self.advance();
                    let declared = self.parse_declared_names(&vars, false)?;
                    self.forget_theorems(&declared);
                    self.constants.extend(declared);
                }
                Token::Assume => {
                    self.advance();
                    if let Token::Ident(name) = self.peek().clone()
                        && *self.peek_n(1) == Token::EqEq
                    {
                        self.advance();
                        self.advance();
                        let expr = self.parse_expr()?;
                        if self.constants.contains(&name) || vars.contains(&name) {
                            self.assumes.push(expr);
                            continue;
                        }
                        self.theorem_names.insert(name.clone());
                        self.definitions.insert(name, expr.clone());
                        self.assumes.push(expr);
                        continue;
                    }
                    let expr = self.parse_expr()?;
                    self.assumes.push(expr);
                }
                Token::Theorem | Token::Lemma => {
                    self.advance();
                    if let Token::Ident(name) = self.peek().clone()
                        && *self.peek_n(1) == Token::EqEq
                        && !self.constants.contains(&name)
                        && !vars.contains(&name)
                    {
                        self.advance();
                        self.advance();
                        let start = self.pos;
                        let warnings = self.warnings.len();
                        let warned_slash = self.warned_slash;
                        match self.parse_expr() {
                            Ok(expr)
                                if self.at_unit_start()
                                    || matches!(self.peek(), Token::Ident(word) if word.as_ref() == "PROOF") =>
                            {
                                self.theorem_names.insert(name.clone());
                                self.definitions.insert(name, expr);
                                if !self.at_unit_start() {
                                    self.skip_to_next_definition();
                                }
                                continue;
                            }
                            _ => {
                                self.pos = start;
                                self.warnings.truncate(warnings);
                                self.warned_slash = warned_slash;
                            }
                        }
                    }
                    self.skip_to_next_definition();
                }
                Token::Recursive => {
                    self.advance();
                    self.parse_recursive_declaration()?;
                }
                Token::Local => {
                    self.advance();
                    if *self.peek() == Token::Instance {
                        self.advance();
                        let inst = self.parse_instance(None, Vec::new())?;
                        self.instances.push(InstanceDecl {
                            local: true,
                            ..inst
                        });
                    } else if let Token::Ident(_) = self.peek() {
                        if let Some(symbol) = Self::infix_op_name(self.peek_n(1)) {
                            self.local_infix_ops.insert(symbol);
                        }
                        self.skip_to_next_definition();
                    }
                }
                Token::Instance => {
                    self.advance();
                    let inst = self.parse_instance(None, Vec::new())?;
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
                    let definition = match &infix {
                        Some((symbol, _)) => self.parse_infix_definition(symbol.clone(), column),
                        None => self.parse_definition(&name, column),
                    };
                    let definition = match definition {
                        Ok(definition) => definition,
                        Err(error) if !has_definition_header => return Err(error),
                        Err(error) => {
                            self.recover_definition(&name, name_pos, name_span, infix, error)
                        }
                    };
                    if self.theorem_names.remove(&name) {
                        self.definitions.remove(&name);
                    }
                    match definition {
                        Definition::Infix { symbol, rhs, body } => {
                            self.user_infix_ops.insert(symbol.clone());
                            self.defined_infix_ops.insert(symbol.clone());
                            self.fn_definitions.insert(symbol, (vec![name, rhs], body));
                        }
                        Definition::Instance(inst) => self.instances.push(inst),
                        Definition::Function(body) => {
                            let body = self.replacement(&name).map_or(body, Expr::Var);
                            self.function_names.insert(name.clone());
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
                                None => body,
                            };
                            let is_zero_arg = params.is_none();
                            if is_zero_arg && name.ends_with("Spec") {
                                self.extract_fairness_and_liveness(&name, name_span, &body);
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
                Token::Invariant => {
                    self.advance();
                    self.expect(Token::EqEq)?;
                    invariants.push(self.parse_expr()?);
                    invariant_names.push(None);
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

        if !self.operator_overrides.is_empty() {
            let rename = |expr: &Expr| self.rename_overridden(expr, &[]);
            init = init.as_ref().map(rename);
            next = next.as_ref().map(rename);
            invariants = invariants.iter().map(rename).collect();
            let fn_definitions = self
                .fn_definitions
                .iter()
                .map(|(name, (params, body))| {
                    let body = self.rename_overridden(body, params);
                    (name.clone(), (params.clone(), body))
                })
                .collect();
            let definitions = self
                .definitions
                .iter()
                .map(|(name, body)| (name.clone(), rename(body)))
                .collect();
            let assumes = self.assumes.iter().map(rename).collect();
            let fairness = self
                .fairness
                .iter()
                .map(|constraint| match constraint {
                    FairnessConstraint::Weak(vars, action) => {
                        FairnessConstraint::Weak(rename(vars), rename(action))
                    }
                    FairnessConstraint::Strong(vars, action) => {
                        FairnessConstraint::Strong(rename(vars), rename(action))
                    }
                })
                .collect();
            let quantified_fairness = self
                .quantified_fairness
                .iter()
                .map(|(var, domain, constraint)| {
                    let bound = std::slice::from_ref(var);
                    (
                        var.clone(),
                        rename(domain),
                        self.rename_overridden(constraint, bound),
                    )
                })
                .collect();
            let liveness_properties = self
                .liveness_properties
                .iter()
                .map(|property| LivenessProperty {
                    formula: rename(&property.formula),
                    ..property.clone()
                })
                .collect();
            let instances = self
                .instances
                .iter()
                .map(|instance| InstanceDecl {
                    substitutions: instance
                        .substitutions
                        .iter()
                        .map(|(param, expr)| (param.clone(), rename(expr)))
                        .collect(),
                    ..instance.clone()
                })
                .collect();
            self.fn_definitions = fn_definitions;
            self.definitions = definitions;
            self.assumes = assumes;
            self.fairness = fairness;
            self.quantified_fairness = quantified_fairness;
            self.liveness_properties = liveness_properties;
            self.instances = instances;
        }

        let mut all_defs: crate::eval::Definitions = self
            .fn_definitions
            .iter()
            .map(|(name, (params, body))| (name.clone(), (params.clone(), Arc::new(body.clone()))))
            .collect();
        for (name, expr) in &self.definitions {
            all_defs.insert(name.clone(), (vec![], std::sync::Arc::new(expr.clone())));
        }

        Ok(Spec {
            vars,
            constants: self.constants.clone(),
            extends: self.extends.clone(),
            definitions: all_defs,
            assumes: self.assumes.clone(),
            instances: self.instances.clone(),
            init,
            next,
            invariants,
            invariant_names,
            fairness: self.fairness.clone(),
            quantified_fairness: self.quantified_fairness.clone(),
            liveness_properties: self.liveness_properties.clone(),
            safety_properties: Vec::new(),
            temporal_assumptions: Vec::new(),
            constant_substitutions: Vec::new(),
            operator_overrides: Default::default(),
            theorem_names: self.theorem_names.clone(),
            infix_symbols: self.user_infix_ops.clone(),
            local_infix_symbols: self.local_infix_ops.clone(),
            defined_infix_symbols: self.defined_infix_ops.clone(),
        })
    }

    /// Drops the theorems named like `declared`, constants or variables a module
    /// declares: a theorem of an inline submodule is not in scope in its enclosing
    /// module, where the declared name refers to the constant or variable.
    fn forget_theorems(&mut self, declared: &[Arc<str>]) {
        for name in declared {
            if self.theorem_names.remove(name) {
                self.definitions.remove(name);
            }
        }
    }

    fn parse_infix_definition(&mut self, symbol: Arc<str>, column: u32) -> Result<Definition> {
        self.advance();
        let rhs = self.expect_ident()?;
        self.expect(Token::EqEq)?;
        let body = self.parse_definition_body(column)?;
        Ok(Definition::Infix { symbol, rhs, body })
    }

    /// The definition a cfg `name <- target` substitution puts in place of `name`.
    fn replacement(&self, name: &Arc<str>) -> Option<Arc<str>> {
        self.operator_overrides
            .get(name)
            .filter(|replaced| self.holds(replaced))
            .map(|replaced| replaced.target.clone())
    }

    fn parse_definition(&mut self, name: &Arc<str>, column: u32) -> Result<Definition> {
        if *self.peek() == Token::LBracket {
            self.advance();
            let binders = self.parse_function_binders()?;
            self.expect(Token::RBracket)?;
            self.expect(Token::EqEq)?;
            let body = self.parse_definition_body(column)?;
            let body = self.function_of(binders, body)?;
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
            let inst = self.parse_instance(Some(name.clone()), params.unwrap_or_default())?;
            return Ok(Definition::Instance(inst));
        }
        let infix_params = params
            .iter()
            .flatten()
            .filter_map(|param| param.strip_prefix('\\'))
            .map(Arc::from)
            .collect();
        let enclosing = std::mem::replace(&mut self.infix_params, infix_params);
        let body = self.parse_definition_body(column);
        self.infix_params = enclosing;
        Ok(Definition::Operator {
            params,
            body: body?,
        })
    }

    fn parse_operator_params(&mut self) -> Result<Vec<Arc<str>>> {
        let mut params = Vec::new();
        loop {
            match self.infix_param() {
                Some(symbol) => {
                    self.pos += 3;
                    params.push(crate::ast::infix_key(&symbol));
                }
                None => params.push(self.parse_param()?),
            }
            if *self.peek() != Token::Comma {
                return Ok(params);
            }
            self.advance();
        }
    }

    fn infix_param(&self) -> Option<Arc<str>> {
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
                let shown: Arc<str> = crate::ast::infix_display(&symbol).into();
                let label = format!("infix operator '{shown}'");
                let body = self.unparsed(&shown, &label, name_span, error);
                Definition::Infix { symbol, rhs, body }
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
                params.push(crate::ast::infix_key(&symbol));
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

    fn extract_fairness_and_liveness(
        &mut self,
        name: &Arc<str>,
        name_span: crate::span::Span,
        expr: &Expr,
    ) {
        let mut liveness = Vec::new();
        let mut warnings = Vec::new();
        crate::ast::collect_temporal(
            expr,
            &mut self.fairness,
            &mut liveness,
            &mut self.quantified_fairness,
            &mut warnings,
        );
        self.liveness_properties
            .extend(liveness.into_iter().map(|formula| LivenessProperty {
                name: name.clone(),
                formula,
                from_specification: true,
                unsupported: None,
            }));
        for warning in warnings {
            self.warnings
                .push(crate::span::Spanned::new(warning, name_span));
        }
    }

    /// The names a `VARIABLES` (`variables` true) or `CONSTANTS` declaration adds.
    /// A module may declare its variables and constants over several statements. As
    /// in SANY, declaring a name again with the same kind is a warning and the name is
    /// declared once, while a name that is both a variable and a constant is an error.
    fn parse_declared_names(
        &mut self,
        vars: &[Arc<str>],
        variables: bool,
    ) -> Result<Vec<Arc<str>>> {
        let mut names: Vec<Arc<str>> = Vec::new();
        loop {
            let span = self.current_span();
            let name = self.parse_param()?;
            let (same_kind, other_kind) = if variables {
                (vars.contains(&name), self.constants.contains(&name))
            } else {
                (self.constants.contains(&name), vars.contains(&name))
            };
            if other_kind {
                return Err(ParseError::new(format!(
                    "`{name}` is declared both as a CONSTANT and as a VARIABLE"
                ))
                .with_span(span));
            }
            if same_kind || names.contains(&name) {
                self.warnings.push(crate::span::Spanned::new(
                    format!("multiple declarations of `{name}`; it is declared once"),
                    span,
                ));
            } else {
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
        let span = self.current_span();
        match self.peek() {
            Token::Ident(name) => {
                let name = name.clone();
                self.advance();
                if *self.peek() == Token::LParen {
                    self.advance();
                    while *self.peek() != Token::RParen && *self.peek() != Token::Eof {
                        self.advance();
                    }
                    if *self.peek() == Token::RParen {
                        self.advance();
                    }
                }
                Ok(name)
            }
            Token::Underscore => {
                self.advance();
                Ok("_".into())
            }
            other => Err(ParseError::new(format!("unexpected {other}"))
                .with_span(span)
                .with_context("identifier or `_`", format!("{other}"))),
        }
    }
}
