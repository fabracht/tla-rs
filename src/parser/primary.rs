use std::cell::RefCell;
use std::collections::BTreeSet;
use std::sync::Arc;

use crate::ast::{Expr, InstanceDecl, TuplePattern, Unmatched, Value};
use crate::lexer::{Token, builtin_operator};
use crate::span::{Span, Spanned};

use super::error::{ParseError, Result};
use super::lexing::Parser;
use super::subexpression::DefinitionBody;

type LetBindings = Vec<(Arc<str>, Expr)>;

#[derive(Debug, Clone)]
pub(super) enum Binder {
    Name(Arc<str>),
    Tuple(Vec<Binder>),
}

pub(super) fn extract_binder(expr: &Expr) -> Option<Binder> {
    match expr {
        Expr::Var(name) if !name.starts_with('@') => Some(Binder::Name(name.clone())),
        Expr::TupleLit(elems) => {
            let mut parts = Vec::with_capacity(elems.len());
            for e in elems {
                parts.push(extract_binder(e)?);
            }
            Some(Binder::Tuple(parts))
        }
        _ => None,
    }
}

impl Binder {
    fn names(&self) -> Vec<Arc<str>> {
        match self {
            Binder::Name(name) => vec![name.clone()],
            Binder::Tuple(parts) => parts.iter().flat_map(Self::names).collect(),
        }
    }

    fn pattern(&self) -> TuplePattern {
        match self {
            Binder::Name(_) => TuplePattern::Name,
            Binder::Tuple(parts) => TuplePattern::Tuple(parts.iter().map(Self::pattern).collect()),
        }
    }

    /// Whether `domain` is written so that every element of it matches this
    /// binder: any set for a name, `S \X T` for a pair of names.
    fn matches_all_of(&self, domain: &Expr) -> bool {
        match (self, domain) {
            (Binder::Name(_), _) => true,
            (Binder::Tuple(parts), Expr::Cartesian(factors)) => {
                parts.len() == factors.len()
                    && parts
                        .iter()
                        .zip(factors)
                        .all(|(part, factor)| part.matches_all_of(factor))
            }
            (Binder::Tuple(_), _) => false,
        }
    }

    /// The pattern the elements of `domain` have to be tested against; `None` when
    /// every one of them matches.
    fn pattern_to_test(&self, domain: &Expr) -> Option<TuplePattern> {
        (!self.matches_all_of(domain)).then(|| self.pattern())
    }
}

/// The names that `bounds` bind.
fn names_of(bounds: &[(Binder, Expr)]) -> Vec<Arc<str>> {
    bounds
        .iter()
        .flat_map(|(binder, _)| binder.names())
        .collect()
}

fn matches_tuple(
    var: &Arc<str>,
    pattern: TuplePattern,
    unmatched: Unmatched,
    later: &[Arc<Expr>],
) -> Expr {
    let var = Box::new(Expr::Var(var.clone()));
    Expr::MatchesTuple(var, Box::new(pattern), unmatched, later.to_vec())
}

/// The variable, domain and body of an expression that binds `binder` over the
/// elements of `domain` it matches, and the names after it over the sets `later`,
/// which those elements are added to. `later` is `None` when no name before needs it.
fn bind_matching(
    parser: &mut Parser,
    binder: Binder,
    domain: Expr,
    body: Expr,
    unmatched: Unmatched,
    later: &mut Option<Vec<Arc<Expr>>>,
) -> Result<(Arc<str>, Box<Expr>, Box<Expr>)> {
    let pattern = binder.pattern_to_test(&domain);
    let (var, body) = wrap_binder(parser, binder, body)?;
    let elements = |domain: Expr, later: &[Arc<Expr>]| match &pattern {
        Some(pattern) => Expr::SetFilter(
            var.clone(),
            Box::new(domain),
            Box::new(matches_tuple(&var, pattern.clone(), unmatched, later)),
        ),
        None => domain,
    };
    let added = later
        .is_some()
        .then(|| Arc::new(elements(domain.clone(), &[])));
    let bound = elements(domain, later.as_deref().unwrap_or_default());
    if let Some(later) = later {
        later.extend(added);
    }
    Ok((var, Box::new(bound), Box::new(body)))
}

/// What to gather the sets of `bounds` in, when one of several is a tuple of names
/// to test.
fn sets_to_gather(bounds: &[(Binder, Expr)]) -> Option<Vec<Arc<Expr>>> {
    let tested = bounds
        .iter()
        .any(|(binder, domain)| binder.pattern_to_test(domain).is_some());
    (tested && bounds.len() > 1).then(Vec::new)
}

pub(super) fn wrap_binder(
    parser: &mut Parser,
    binder: Binder,
    body: Expr,
) -> Result<(Arc<str>, Expr)> {
    let mut seen: Vec<Arc<str>> = Vec::new();
    check_binder_unique(&binder, &mut seen)?;
    match binder {
        Binder::Name(name) => Ok((name, body)),
        Binder::Tuple(parts) => {
            let tup_name = parser.fresh_tuple_name();
            let wrapped = wrap_tuple_lets(parser, &tup_name, parts, body);
            Ok((tup_name, wrapped))
        }
    }
}

fn check_binder_unique(binder: &Binder, seen: &mut Vec<Arc<str>>) -> Result<()> {
    match binder {
        Binder::Name(name) => {
            if seen.iter().any(|n| n == name) {
                return Err(ParseError::new(format!("multiply-defined symbol '{name}'")));
            }
            seen.push(name.clone());
            Ok(())
        }
        Binder::Tuple(parts) => {
            for part in parts {
                check_binder_unique(part, seen)?;
            }
            Ok(())
        }
    }
}

fn tuple_binder_not_alone() -> ParseError {
    ParseError::new("a tuple of bound names cannot share its `\\in` with other names")
}

fn wrap_tuple_lets(
    parser: &mut Parser,
    tup_name: &Arc<str>,
    parts: Vec<Binder>,
    mut body: Expr,
) -> Expr {
    for (i, part) in parts.into_iter().enumerate().rev() {
        let access = Expr::TupleAccess(Box::new(Expr::Var(tup_name.clone())), i);
        match part {
            Binder::Name(name) => {
                body = Expr::Let(name, Box::new(access), Box::new(body));
            }
            Binder::Tuple(inner) => {
                let inner_tup = parser.fresh_tuple_name();
                let inner_body = wrap_tuple_lets(parser, &inner_tup, inner, body);
                body = Expr::Let(inner_tup, Box::new(access), Box::new(inner_body));
            }
        }
    }
    body
}

/// The operator `name` as a `LAMBDA` with `params` that calls it.
fn as_lambda(name: &Arc<str>, params: Vec<Arc<str>>) -> Expr {
    let args = params.iter().cloned().map(Expr::Var).collect();
    Expr::Lambda(params, Box::new(Expr::FnCall(name.clone(), args)))
}

/// An argument of a call that is inlined.
enum Operand {
    /// Substituted where the parameter is called.
    Operator(Expr),
    Value(Expr),
}

impl Operand {
    fn expr(&self) -> &Expr {
        match self {
            Operand::Operator(expr) | Operand::Value(expr) => expr,
        }
    }
}

impl Parser {
    pub(super) fn parse_binder(&mut self) -> Result<Binder> {
        if *self.peek() == Token::LAngle {
            let opening = self.current_span();
            self.advance();
            if *self.peek() == Token::RAngle {
                return Err(ParseError::new("empty tuple binder").with_span(self.current_span()));
            }
            let mut parts = vec![self.parse_binder()?];
            while *self.peek() == Token::Comma {
                self.advance();
                parts.push(self.parse_binder()?);
            }
            let closing = self.current_span();
            self.expect(Token::RAngle)?;
            let binder = Binder::Tuple(parts);
            check_binder_unique(&binder, &mut Vec::new())
                .map_err(|error| error.with_span(opening.merge(closing)))?;
            Ok(binder)
        } else {
            Ok(Binder::Name(self.expect_ident()?))
        }
    }
}

impl Parser {
    pub(super) fn parse_primary(&mut self) -> Result<Expr> {
        if let Some(label) = self.consume_label() {
            let labeled = self.parse_expr()?;
            return Ok(super::expr::wrap_with_label(labeled, Some(label)));
        }
        if let Some(call) = self.parse_infix_operator_call()? {
            return Ok(call);
        }
        let span = self.current_span();
        match self.peek().clone() {
            Token::Int(n) => {
                self.advance();
                Ok(Expr::Lit(Value::Int(n)))
            }
            Token::Str(s) => {
                self.advance();
                Ok(Expr::Lit(Value::Str(s)))
            }
            Token::True => {
                self.advance();
                Ok(Expr::Lit(Value::Bool(true)))
            }
            Token::False => {
                self.advance();
                Ok(Expr::Lit(Value::Bool(false)))
            }
            Token::At => {
                self.advance();
                Ok(self.old_value())
            }
            Token::Ident(name) if name.starts_with("WF_") || name.starts_with("SF_") => {
                let weak = name.starts_with("WF_");
                let named: Arc<str> = name[3..].into();
                self.advance();
                let subscript = match named.as_ref() {
                    "" => self.parse_subscript(true)?,
                    "TRUE" => Expr::Lit(Value::Bool(true)),
                    "FALSE" => Expr::Lit(Value::Bool(false)),
                    _ => self.qualified_subscript(named, true)?,
                };
                self.expect(Token::LParen)?;
                let action = self.parse_expr()?;
                self.expect(Token::RParen)?;
                let (subscript, action) = (Box::new(subscript), Box::new(action));
                Ok(if weak {
                    Expr::WeakFairness(subscript, action)
                } else {
                    Expr::StrongFairness(subscript, action)
                })
            }
            Token::Ident(name) => {
                self.advance();
                if self.at_selector(self.selects_by_label(&name)) {
                    return self.select_subexpression(name, span, Vec::new());
                }
                let overridden = self.overrides_here(&name);
                if *self.peek() == Token::LParen {
                    self.advance();
                    let mut args = Vec::new();
                    if *self.peek() != Token::RParen {
                        args.push(self.parse_argument()?);
                        while *self.peek() == Token::Comma {
                            self.advance();
                            args.push(self.parse_argument()?);
                        }
                    }
                    self.expect(Token::RParen)?;
                    self.call_arguments = Some((self.pos, args.len()));
                    if self.at_selector(self.selects_by_label(&name)) {
                        return self.select_subexpression(name, span, args);
                    }
                    match self.let_instance_alias(&name) {
                        Some(alias) if *self.peek() == Token::Bang => Ok(Expr::FnCall(alias, args)),
                        _ if overridden => Ok(Expr::FnCall(name, args)),
                        _ => self.apply_operator(name, args),
                    }
                } else if let Some(alias) = self
                    .let_instance_alias(&name)
                    .filter(|_| *self.peek() == Token::Bang)
                {
                    Ok(Expr::Var(alias))
                } else if overridden {
                    Ok(Expr::Var(name))
                } else if !self.let_scope.contains(&name)
                    && !self.function_names.contains(&name)
                    && !self.named_definitions.contains(&name)
                    && let Some(def) = self.definitions.get(&name)
                {
                    Ok(def.clone())
                } else {
                    Ok(Expr::Var(name))
                }
            }
            Token::LParen => {
                self.advance();
                let expr = self.parse_expr()?;
                self.expect(Token::RParen)?;
                Ok(expr)
            }
            Token::LBrace => {
                self.advance();
                self.parse_set_or_fn()
            }
            Token::LBracket => {
                self.advance();
                self.parse_record_or_fn()
            }
            Token::LAngle => {
                self.advance();
                self.parse_tuple()
            }
            Token::And => self.parse_junction_list(Expr::And),
            Token::Or => self.parse_junction_list(Expr::Or),
            Token::Land | Token::Lor => {
                let operator = self.peek();
                Err(ParseError::new(format!("unexpected {operator}"))
                    .with_span(span)
                    .with_context("expression", format!("{operator}"))
                    .with_help(
                        "a junction list is written with `/\\` or `\\/`; `\\land` and `\\lor` only join two expressions",
                    ))
            }
            other => Err(ParseError::new(format!("unexpected {other}"))
                .with_span(span)
                .with_context("expression", format!("{other}"))),
        }
    }

    /// Whether the current token is an infix operator applied in prefix form to
    /// two arguments, `&(a, b)` for `a & b`, as SANY accepts it. `-(a, b)` is
    /// `a - b`, and `-(a)` is the prefix minus.
    pub(super) fn at_infix_operator_call(&self) -> bool {
        let junction = matches!(self.peek(), Token::And | Token::Or);
        let infix = super::precedence::operator(self.peek(), super::precedence::Fixity::Infix);
        if junction || infix.is_none() || *self.peek_n(1) != Token::LParen {
            return false;
        }
        let open = self.pos + 1;
        self.closing_bracket(open)
            .is_some_and(|close| self.top_level_items(open + 1, close) == 2)
    }

    /// The infix operator applied in prefix form at the current token, or `None`
    /// when the current token does not start one (see [`Self::at_infix_operator_call`]).
    pub(super) fn parse_infix_operator_call(&mut self) -> Result<Option<Expr>> {
        if !self.at_infix_operator_call() {
            return Ok(None);
        }
        let symbol = Self::infix_op_name(self.peek());
        let span = self.current_span();
        let Some(Expr::Lambda(params, body)) = self.operator_as_lambda() else {
            return Ok(None);
        };
        self.expect(Token::LParen)?;
        let left = self.parse_argument()?;
        self.expect(Token::Comma)?;
        let right = self.parse_argument()?;
        self.expect(Token::RParen)?;
        if let Some(symbol) =
            symbol.filter(|symbol| self.at_selector(self.selects_by_label(symbol)))
        {
            return self
                .select_subexpression(symbol, span, vec![left, right])
                .map(Some);
        }
        let arguments: Vec<(Arc<str>, Expr)> = params.into_iter().zip([left, right]).collect();
        Ok(Some(crate::substitution::substitute_expr(
            &body, &arguments,
        )))
    }

    pub(super) fn parse_argument(&mut self) -> Result<Expr> {
        match self.infix_operator_argument() {
            Some(operator) => Ok(operator),
            None => self.parse_expr(),
        }
    }

    fn infix_operator_argument(&mut self) -> Option<Expr> {
        match self.peek_n(1) {
            Token::Comma | Token::RParen => self.operator_as_lambda(),
            _ => None,
        }
    }

    /// The substitution for an `INSTANCE ... WITH` parameter: an operator symbol
    /// alone, `\leq`, as the operator it names, ending at `,`, at `IN` or at the next unit,
    /// or else an expression.
    fn parse_substitution(&mut self) -> Result<Expr> {
        let ends = match self.peek_n(1) {
            Token::Comma | Token::Def => true,
            _ => {
                self.pos += 1;
                let at_unit = self.at_unit_start();
                self.pos -= 1;
                at_unit
            }
        };
        match ends.then(|| self.operator_as_lambda()).flatten() {
            Some(operator) => Ok(operator),
            None => self.parse_expr(),
        }
    }

    /// The operator symbol at the current token as `LAMBDA lhs$, rhs$ : lhs$ op rhs$`,
    /// or `None` when the token is an operand rather than an operator.
    fn operator_as_lambda(&mut self) -> Option<Expr> {
        let operator = self.tokens.get(self.pos)?.clone();
        let operand = matches!(
            operator.value,
            Token::Ident(_)
                | Token::Int(_)
                | Token::Str(_)
                | Token::True
                | Token::False
                | Token::At
        );
        if operand {
            return None;
        }
        let params: [Arc<str>; 2] = ["lhs$".into(), "rhs$".into()];
        let operand_token =
            |name: &Arc<str>| Spanned::new(Token::Ident(name.clone()), operator.span);
        let application = vec![
            operand_token(&params[0]),
            operator.clone(),
            operand_token(&params[1]),
            Spanned::new(Token::Eof, operator.span),
        ];
        let tokens = std::mem::replace(&mut self.tokens, application);
        let pos = std::mem::replace(&mut self.pos, 0);
        let list_cols = std::mem::take(&mut self.list_col_stack);
        let parsed = self.parse_expr();
        let consumed = *self.peek() == Token::Eof;
        self.list_col_stack = list_cols;
        self.tokens = tokens;
        self.pos = pos;
        let body = parsed.ok().filter(|_| consumed)?;
        self.advance();
        Some(Expr::Lambda(params.to_vec(), Box::new(body)))
    }

    /// `name(args)`: the operator's body with the arguments inlined when it is a
    /// non-recursive operator defined earlier and not shadowed by a `LET`, a call
    /// resolved at evaluation otherwise, also when an argument that it uses can have
    /// another value at its next use: the call evaluates it once, and a `LET` in an action at
    /// each use.
    pub(super) fn apply_operator(&self, name: Arc<str>, args: Vec<Expr>) -> Result<Expr> {
        let inlined = (!self.recursive_names.contains(&name) && !self.let_scope.contains(&name))
            .then(|| self.fn_definitions.get(&name))
            .flatten();
        match inlined {
            Some((params, _)) if params.len() != args.len() => Err(format!(
                "function {} expects {} args, got {}",
                name,
                params.len(),
                args.len()
            )
            .into()),
            Some((params, body)) => {
                let is_operator = |arg: &Expr| self.operator_argument(arg, body).is_some();
                let varies = |(param, arg): (&Arc<str>, &Expr)| {
                    crate::eval::uses_name(body, param) && self.varies_within_step(arg)
                };
                let is_called =
                    params.iter().zip(&args).any(varies) && !args.iter().any(is_operator);
                Ok(match is_called {
                    true => Expr::FnCall(name, args),
                    false => self.inline_call(params, body, args),
                })
            }
            None => Ok(Expr::FnCall(name, args)),
        }
    }

    /// Whether `expr`, or a definition it uses, makes a random choice, runs a side effect or
    /// reads what one changes.
    fn varies_within_step(&self, expr: &Expr) -> bool {
        let seen = RefCell::new(BTreeSet::new());
        self.varies_through_definitions(expr, &seen)
    }

    fn varies_through_definitions(&self, expr: &Expr, seen: &RefCell<BTreeSet<Arc<str>>>) -> bool {
        crate::eval::visit_subexpressions(expr, &|part| {
            let name = match part {
                Expr::Var(name) | Expr::FnCall(name, _) | Expr::CustomOp(name, ..) => name,
                _ => return crate::eval::varies_itself_within_step(part),
            };
            let with_parameters = self.fn_definitions.get(name).map(|(_, body)| body);
            let body = with_parameters.or_else(|| self.definitions.get(name));
            body.is_some_and(|body| {
                let is_new = seen.borrow_mut().insert(name.clone());
                is_new && self.varies_through_definitions(body, seen)
            })
        })
    }

    /// `body` with `params` bound to `args`, as a call of the operator they belong
    /// to. An operator argument is substituted where its parameter is called; a
    /// value argument is bound by a `LET`, so it is evaluated once, unless the body
    /// primes its parameter: priming a parameter primes the argument expression,
    /// which a bound value has lost, so that argument is substituted too. A value
    /// parameter whose name occurs in another argument is renamed first, so its
    /// `LET` cannot capture that occurrence (`Pair(a, b) == <<a, b>>` called as
    /// `Pair(b, 1)`), and so is one whose name occurs in its own argument when that is
    /// a function, which the `LET` would make a recursive definition (`Sum(f)` called
    /// as `Sum([i \in S |-> f[i] + 1])`); otherwise the call keeps the shape that names its
    /// action. An argument that is substituted is bound by a `LET` too when an instance that a
    /// `LET` of the body declares can read its parameter. With an operator argument, every parameter, binder and `LET` operator of the
    /// body and of that argument gets a name no other call has: the argument can bring a
    /// call of a `LET` operator into the body, and what that operator reads is looked up
    /// where it is called.
    pub(super) fn inline_call(&self, params: &[Arc<str>], body: &Expr, args: Vec<Expr>) -> Expr {
        let operators: Vec<Option<Expr>> = args
            .iter()
            .map(|arg| self.operator_argument(arg, body))
            .collect();
        if operators.iter().all(Option::is_none) {
            return self.inline_operands(params, body, args.into_iter().map(Operand::Value));
        }
        let (params, body) = self.with_own_names(params, body);
        let operands = operators
            .into_iter()
            .zip(args)
            .map(|(operator, arg)| match operator {
                Some(operator) => Operand::Operator(self.with_own_names(&[], &operator).1),
                None => Operand::Value(arg),
            });
        self.inline_operands(&params, &body, operands)
    }

    /// The operator `params` `body` with names for its parameters, binders and `LET`
    /// operators that nothing else in the module has.
    fn with_own_names(&self, params: &[Arc<str>], body: &Expr) -> (Vec<Arc<str>>, Expr) {
        let level = self.named_levels.get();
        let named = crate::substitution::with_distinct_binders(params, body, &[], level);
        let next = crate::eval::binder_names(&named.1)
            .iter()
            .chain(&named.0)
            .map(|name| crate::substitution::level_inside(name))
            .fold(level, usize::max);
        self.named_levels.set(next);
        named
    }

    fn inline_operands(
        &self,
        params: &[Arc<str>],
        body: &Expr,
        operands: impl Iterator<Item = Operand>,
    ) -> Expr {
        let operands: Vec<Operand> = operands.collect();
        let args: Vec<&Expr> = operands.iter().map(Operand::expr).collect();
        let no_defs = crate::eval::Definitions::new();
        let primes = |param: &Arc<str>| {
            crate::eval::primes_parameter(body, std::slice::from_ref(param), &no_defs)
        };
        let mut substitutions: Vec<(Arc<str>, Expr)> = Vec::new();
        let mut bindings: Vec<(Arc<str>, Expr)> = Vec::new();
        for (index, (param, operand)) in params.iter().zip(&operands).enumerate() {
            let arg = operand.expr();
            let captured = args
                .iter()
                .enumerate()
                .any(|(other, a)| other != index && crate::eval::mentions(a, param))
                || (matches!(arg, Expr::FnDef(..)) && crate::eval::mentions(arg, param));
            let is_substituted = matches!(operand, Operand::Operator(_)) || primes(param);
            if is_substituted && crate::substitution::is_read_by_instance(param, body) {
                bindings.push((param.clone(), crate::substitution::let_binding(arg)));
            }
            match operand {
                Operand::Operator(Expr::Lambda(..))
                    if crate::substitution::is_read_by_instance(param, body) => {}
                Operand::Operator(operator) => {
                    substitutions.push((param.clone(), operator.clone()))
                }
                Operand::Value(_) if primes(param) => {
                    substitutions.push((param.clone(), arg.clone()))
                }
                Operand::Value(_) if captured => {
                    let fresh = crate::substitution::fresh_name(param, |candidate| {
                        crate::eval::mentions(body, candidate)
                            || args.iter().any(|a| crate::eval::mentions(a, candidate))
                            || params.contains(candidate)
                    });
                    substitutions.push((param.clone(), Expr::Var(fresh.clone())));
                    bindings.push((fresh, arg.clone()));
                }
                Operand::Value(_) => bindings.push((param.clone(), arg.clone())),
            }
        }
        let inlined = if substitutions.is_empty() {
            body.clone()
        } else {
            crate::substitution::substitute_expr(body, &substitutions)
        };
        bindings.into_iter().fold(inlined, |result, (name, arg)| {
            Expr::Let(name, Box::new(arg), Box::new(result))
        })
    }

    /// An argument that is an operator rather than a value: a `LAMBDA`, the name
    /// of an operator with parameters, one of a `LET` too (as the equivalent `LAMBDA`), or an operator
    /// of an `INSTANCE`, so that a call of the parameter it is passed for becomes a
    /// call of that operator. The name of a function defined at the top level is
    /// passed as itself too, so applying the parameter applies the function
    /// without building it (`f[n \in Nat]`); its body refers to no bound variable
    /// that the operator could rebind. It is passed as a value instead when the
    /// operator's `body` uses the same name, which could stand for something else
    /// there.
    fn operator_argument(&self, arg: &Expr, body: &Expr) -> Option<Expr> {
        match arg {
            Expr::Lambda(_, _) => Some(arg.clone()),
            Expr::QualifiedCall(_, _, instance_args) if instance_args.is_empty() => {
                Some(arg.clone())
            }
            Expr::Var(name)
                if !self.let_scope.contains(name)
                    && self.function_names.contains(name)
                    && !crate::eval::expr_references(body, name) =>
            {
                Some(arg.clone())
            }
            Expr::Var(name) if !self.let_scope.contains(name) => {
                let (params, _) = self.fn_definitions.get(name)?;
                (!params.is_empty()).then(|| as_lambda(name, params.clone()))
            }
            Expr::Var(name) => {
                let (_, arity) = self.let_arities.iter().rfind(|(other, _)| other == name)?;
                let params = (1..=*arity).map(|index| format!("p{index}").into());
                (*arity > 0).then(|| as_lambda(name, params.collect()))
            }
            _ => None,
        }
    }

    pub(super) fn parse_set_or_fn(&mut self) -> Result<Expr> {
        if *self.peek() == Token::RBrace {
            self.advance();
            return Ok(Expr::SetEnum(vec![]));
        }

        let starts_with_binder = matches!(self.peek(), Token::Ident(_) | Token::LAngle);
        let start = self.instances.len();
        let first = self.parse_expr()?;
        let mapped = start..self.instances.len();

        match self.peek() {
            Token::DotDot => {
                self.advance();
                let last = self.parse_expr()?;
                self.expect(Token::RBrace)?;
                Ok(Expr::SetRange(Box::new(first), Box::new(last)))
            }
            Token::Comma => {
                let mut elems = vec![first];
                while *self.peek() == Token::Comma {
                    self.advance();
                    elems.push(self.parse_expr()?);
                }
                self.expect(Token::RBrace)?;
                Ok(Expr::SetEnum(elems))
            }
            Token::Colon => {
                self.advance();
                let after_colon_span = self.current_span();
                let after_colon = self.parse_expr()?;
                if starts_with_binder
                    && let Expr::In(var_expr, domain) = &first
                    && let Some(binder) = extract_binder(var_expr)
                {
                    self.expect(Token::RBrace)?;
                    self.bind_around(mapped.end..self.instances.len(), &binder.names());
                    let pattern = binder.pattern_to_test(domain);
                    let (var, predicate) = wrap_binder(self, binder, after_colon)?;
                    let predicate = match pattern {
                        Some(pattern) => Expr::And(
                            Box::new(matches_tuple(&var, pattern, Unmatched::Skipped, &[])),
                            Box::new(predicate),
                        ),
                        None => predicate,
                    };
                    return Ok(Expr::SetFilter(var, domain.clone(), Box::new(predicate)));
                }
                let mut bounds = vec![(after_colon_span, after_colon)];
                while *self.peek() == Token::Comma {
                    self.advance();
                    bounds.push((self.current_span(), self.parse_expr()?));
                }
                self.expect(Token::RBrace)?;
                self.build_set_map(first, mapped, bounds)
            }
            Token::RBrace => {
                self.advance();
                Ok(Expr::SetEnum(vec![first]))
            }
            _ => {
                let span = self.current_span();
                let tok = self.peek().clone();
                Err(ParseError::new(format!("unexpected {tok} in set literal")).with_span(span))
            }
        }
    }

    /// Build a set-image comprehension `{e : x \in S, y \in T, ...}` from the
    /// mapped expression and its bounds. A single bound variable is one `SetMap`;
    /// each enclosing one maps the accumulated set and flattens it, so
    /// `{e : x \in S, y \in T}` is `UNION {{e : y \in T} : x \in S}`.
    /// `instances` are those declared in the mapped expression.
    fn build_set_map(
        &mut self,
        body: Expr,
        instances: std::ops::Range<usize>,
        bounds: Vec<(Span, Expr)>,
    ) -> Result<Expr> {
        let bounds = self.group_bounds(bounds)?;
        self.bind_around(instances, &names_of(&bounds));
        let mut later = sets_to_gather(&bounds);
        let mut iter = bounds.into_iter().rev();
        let (binder, domain) = iter.next().ok_or_else(|| self.set_map_error())?;
        let (var, domain, body) = bind_matching(
            self,
            binder,
            domain,
            body,
            Unmatched::Unspecified,
            &mut later,
        )?;
        let mut result = Expr::SetMap(var, domain, body);
        for (binder, domain) in iter {
            let (var, domain, body) = bind_matching(
                self,
                binder,
                domain,
                result,
                Unmatched::Unspecified,
                &mut later,
            )?;
            result = Expr::BigUnion(Box::new(Expr::SetMap(var, domain, body)));
        }
        Ok(result)
    }

    fn set_map_error(&self) -> ParseError {
        ParseError::new("expected {e : x \\in S, ...} in set comprehension")
            .with_span(self.current_span())
    }

    /// The argument of a function application `f[e]`, or the tuple `<<a, b>>` of
    /// the arguments of `f[a, b]`, a function of several arguments being a
    /// function of their tuple.
    pub(super) fn parse_arguments(&mut self) -> Result<Expr> {
        let first = self.parse_expr()?;
        if *self.peek() != Token::Comma {
            return Ok(first);
        }
        let mut arguments = vec![first];
        while *self.peek() == Token::Comma {
            self.advance();
            arguments.push(self.parse_expr()?);
        }
        Ok(Expr::TupleLit(arguments))
    }

    /// The bound variables of a function, up to `|->` in a constructor or `]` in a
    /// definition: `x \in S`, `<<y, z>> \in T` and `u, v \in U`, separated by
    /// commas, each paired with its domain.
    pub(super) fn parse_function_binders(&mut self) -> Result<Vec<(Binder, Expr)>> {
        let mut items = Vec::new();
        loop {
            items.push((self.current_span(), self.parse_expr()?));
            if *self.peek() != Token::Comma {
                break;
            }
            self.advance();
        }
        self.group_bounds(items)
    }

    /// The bounds `x \in S`, `<<y, z>> \in T` and `u, v \in U` written as `items`,
    /// each name or tuple paired with its domain. A tuple is the only binder of its
    /// domain, and no name is bound twice, as SANY requires.
    fn group_bounds(&self, items: Vec<(Span, Expr)>) -> Result<Vec<(Binder, Expr)>> {
        let mut binders = Vec::new();
        let mut pending = Vec::new();
        let mut seen = Vec::new();
        for (span, item) in items {
            let (bound, domain) = match item {
                Expr::In(bound, domain) => (*bound, Some(*domain)),
                other => (other, None),
            };
            let binder = match extract_binder(&bound) {
                Some(Binder::Tuple(_)) if domain.is_none() || !pending.is_empty() => {
                    Err(tuple_binder_not_alone())
                }
                Some(binder) => Ok(binder),
                None => Err(ParseError::new(
                    "expected a bound name or a tuple of names before `\\in`",
                )),
            }
            .and_then(|binder| check_binder_unique(&binder, &mut seen).map(|()| binder))
            .map_err(|error| error.with_span(span))?;
            pending.push(binder);
            if let Some(domain) = domain {
                binders.extend(pending.drain(..).map(|binder| (binder, domain.clone())));
            }
        }
        if !pending.is_empty() {
            return Err(ParseError::new(format!(
                "expected `\\in` after the bound variables, found {}",
                self.peek()
            ))
            .with_span(self.current_span()));
        }
        Ok(binders)
    }

    /// The function of `binders` with value `body`: one bound variable ranges over
    /// its domain, and several over the product of their domains, so the function
    /// is applied to the tuple of their values, as in `f[a, b]`. Its value at a
    /// point a tuple of names does not match is an error where it is evaluated.
    /// `declared` is the number of instances declared before `body`.
    pub(super) fn function_of(
        &mut self,
        mut binders: Vec<(Binder, Expr)>,
        body: Expr,
        declared: usize,
    ) -> Result<Expr> {
        self.bind_around(declared..self.instances.len(), &names_of(&binders));
        let (binder, domain) = match binders.len() {
            1 => binders.remove(0),
            _ => {
                let (binders, domains): (Vec<Binder>, Vec<Expr>) = binders.into_iter().unzip();
                (Binder::Tuple(binders), Expr::Cartesian(domains))
            }
        };
        let pattern = binder.pattern_to_test(&domain);
        let (var, body) = wrap_binder(self, binder, body)?;
        let body = match pattern {
            Some(pattern) => Expr::Case(vec![(
                matches_tuple(&var, pattern, Unmatched::Unspecified, &[]),
                body,
            )]),
            None => body,
        };
        Ok(Expr::FnDef(var, Box::new(domain), Box::new(body)))
    }

    pub(super) fn parse_record_or_fn(&mut self) -> Result<Expr> {
        let start_pos = self.pos;

        if *self.peek() == Token::RBracket {
            self.advance();
            return Ok(Expr::SetEnum(vec![]));
        }

        let first = self.parse_expr()?;

        let binds = match &first {
            Expr::In(lhs, _) => extract_binder(lhs).is_some(),
            other => extract_binder(other).is_some(),
        };
        if *self.peek() == Token::Comma && binds {
            self.pos = start_pos;
            let binders = self.parse_function_binders()?;
            self.expect(Token::MapsTo)?;
            let declared = self.instances.len();
            let body = self.parse_expr()?;
            self.expect(Token::RBracket)?;
            return self.function_of(binders, body, declared);
        }

        if *self.peek() == Token::RightArrow {
            self.advance();
            let codomain = self.parse_expr()?;
            self.expect(Token::RBracket)?;
            return Ok(Expr::FunctionSet(Box::new(first), Box::new(codomain)));
        } else if *self.peek() == Token::Except {
            self.advance();
            let updates = self.parse_except_updates()?;
            self.expect(Token::RBracket)?;
            return Ok(Expr::Except(Box::new(first), updates));
        } else if matches!(self.peek(), Token::MapsTo | Token::Colon | Token::In) {
            if *self.peek() == Token::MapsTo
                && let Expr::In(lhs, domain) = &first
                && let Some(binder) = extract_binder(lhs)
                && matches!(binder, Binder::Tuple(_))
            {
                let domain = domain.as_ref().clone();
                self.advance();
                let declared = self.instances.len();
                let body = self.parse_expr()?;
                self.expect(Token::RBracket)?;
                return self.function_of(vec![(binder, domain)], body, declared);
            }
            self.pos = start_pos;
        } else if *self.peek() == Token::RBracket {
            self.advance();
            if *self.peek() == Token::Underscore {
                self.advance();
                let subscript = self.parse_subscript(false)?;
                return Ok(self.box_action_step(first, subscript));
            }
            return Ok(first);
        } else {
            self.expect(Token::RBracket)?;
            return Ok(first);
        }

        if let Token::Ident(_) = self.peek() {
            let name = self.expect_ident()?;

            if *self.peek() == Token::MapsTo {
                self.advance();
                let val = self.parse_expr()?;
                let mut fields = vec![(name, val)];
                while *self.peek() == Token::Comma {
                    self.advance();
                    let field_name = self.expect_ident()?;
                    self.expect(Token::MapsTo)?;
                    let field_val = self.parse_expr()?;
                    fields.push((field_name, field_val));
                }
                self.expect(Token::RBracket)?;
                return Ok(Expr::RecordLit(fields));
            } else if *self.peek() == Token::Colon {
                self.advance();
                let domain = self.parse_expr()?;
                let mut fields = vec![(name, domain)];
                while *self.peek() == Token::Comma {
                    self.advance();
                    let field_name = self.expect_ident()?;
                    self.expect(Token::Colon)?;
                    let field_domain = self.parse_expr()?;
                    fields.push((field_name, field_domain));
                }
                self.expect(Token::RBracket)?;
                return Ok(Expr::RecordSet(fields));
            } else if *self.peek() == Token::In {
                self.advance();
                let domain = self.parse_expr()?;
                self.expect(Token::MapsTo)?;
                let declared = self.instances.len();
                let body = self.parse_expr()?;
                self.expect(Token::RBracket)?;
                self.bind_around(declared..self.instances.len(), std::slice::from_ref(&name));
                return Ok(Expr::FnDef(name, Box::new(domain), Box::new(body)));
            } else {
                self.pos = start_pos;
            }
        }

        let expr = self.parse_expr()?;
        if *self.peek() == Token::Except {
            self.advance();
            let updates = self.parse_except_updates()?;
            self.expect(Token::RBracket)?;
            Ok(Expr::Except(Box::new(expr), updates))
        } else {
            self.expect(Token::RBracket)?;
            Ok(Expr::FnApp(
                Box::new(Expr::Var("_fn".into())),
                Box::new(expr),
            ))
        }
    }

    /// The subscript after `_` in `[A]_v`, `<<A>>_v`, `WF_v` and `SF_v`: a variable
    /// or definition name, or a parenthesized expression, tuple or record.
    /// `[A]_v` as an action: an `A` step, or one that leaves `v` unchanged.
    fn box_action_step(&self, action: Expr, subscript: Expr) -> Expr {
        let names: Option<Vec<Arc<str>>> = match &subscript {
            Expr::Var(name) => Some(vec![name.clone()]),
            Expr::TupleLit(items) => items
                .iter()
                .map(|item| match item {
                    Expr::Var(name) => Some(name.clone()),
                    _ => None,
                })
                .collect(),
            _ => None,
        };
        let unchanged = match names {
            Some(names) => Expr::Unchanged(names),
            None => Expr::Eq(
                Box::new(crate::substitution::prime_distribute(
                    &subscript,
                    &self.constants,
                )),
                Box::new(subscript),
            ),
        };
        Expr::Or(Box::new(action), Box::new(unchanged))
    }

    pub(super) fn parse_subscript(&mut self, is_fairness: bool) -> Result<Expr> {
        match self.peek() {
            Token::Ident(_) => {
                let name = self.expect_ident()?;
                self.qualified_subscript(name, is_fairness)
            }
            token if builtin_operator(token).is_some_and(|(_, arity)| arity == 0) => {
                match self.peek_n(1) {
                    Token::Prime | Token::LBracket | Token::Dot => Err(ParseError::new(
                        "a subscript that is more than a name needs parentheses",
                    )),
                    _ => self.parse_unary(),
                }
            }
            _ => self.parse_primary(),
        }
    }

    /// The subscript that starts with `name`: a name, or an operator of an instance, which can
    /// take arguments, `I(1)!G`. In a fairness formula, `WF_Op(1)(A)`, the parentheses before
    /// those of the action hold the arguments of the subscript.
    fn qualified_subscript(&mut self, name: Arc<str>, is_fairness: bool) -> Result<Expr> {
        let args = self.parse_subscript_arguments(is_fairness)?;
        let mut subscript = match (*self.peek() == Token::Bang, args) {
            (false, None) => return Ok(Expr::Var(name)),
            (false, Some(args)) => return self.apply_operator(name, args),
            (true, args) => {
                let instance = self.let_instance_alias(&name).unwrap_or(name);
                match args {
                    None => Expr::Var(instance),
                    Some(args) => Expr::FnCall(instance, args),
                }
            }
        };
        while *self.peek() == Token::Bang {
            self.advance();
            let operator = self.expect_ident()?;
            let args = self.parse_subscript_arguments(is_fairness)?;
            subscript = self.qualified_call(subscript, operator, args.unwrap_or_default());
        }
        Ok(subscript)
    }

    /// The arguments of the name before in a subscript, if the parentheses here hold some.
    fn parse_subscript_arguments(&mut self, is_fairness: bool) -> Result<Option<Vec<Expr>>> {
        if *self.peek() != Token::LParen {
            return Ok(None);
        }
        let end = super::standard_names::after_group(&self.tokens, self.pos);
        match self.tokens.get(end).map(|token| &token.value) {
            Some(Token::Bang) => self.parse_call_arguments().map(Some),
            Some(Token::LParen) if is_fairness => self.parse_call_arguments().map(Some),
            _ => Ok(None),
        }
    }

    pub(super) fn parse_tuple(&mut self) -> Result<Expr> {
        if *self.peek() == Token::RAngle {
            self.advance();
            if *self.peek() == Token::Underscore {
                self.advance();
                let subscript = self.parse_subscript(false)?;
                return Ok(Expr::DiamondAction(
                    Box::new(Expr::TupleLit(vec![])),
                    Box::new(subscript),
                ));
            }
            return Ok(Expr::TupleLit(vec![]));
        }

        let first = self.parse_expr()?;
        if *self.peek() == Token::RAngle {
            self.advance();
            if *self.peek() == Token::Underscore {
                self.advance();
                let subscript = self.parse_subscript(false)?;
                return Ok(Expr::DiamondAction(Box::new(first), Box::new(subscript)));
            }
            return Ok(Expr::TupleLit(vec![first]));
        }

        let mut elems = vec![first];
        while *self.peek() == Token::Comma {
            self.advance();
            elems.push(self.parse_expr()?);
        }
        self.expect(Token::RAngle)?;
        if *self.peek() == Token::Underscore {
            self.advance();
            let subscript = self.parse_subscript(false)?;
            return Ok(Expr::DiamondAction(
                Box::new(Expr::TupleLit(elems)),
                Box::new(subscript),
            ));
        }
        Ok(Expr::TupleLit(elems))
    }

    pub(super) fn parse_unchanged(&mut self) -> Result<Expr> {
        if !self.unchanged_names_ahead() {
            return self.parse_unchanged_expression();
        }
        match self.peek() {
            Token::LParen => {
                self.advance();
                let operand = self.parse_unchanged()?;
                self.expect(Token::RParen)?;
                Ok(operand)
            }
            Token::LAngle => {
                self.advance();
                let mut vars = Vec::new();
                if *self.peek() != Token::RAngle {
                    vars.push(self.unchanged_name()?);
                    while *self.peek() == Token::Comma {
                        self.advance();
                        vars.push(self.unchanged_name()?);
                    }
                }
                self.expect(Token::RAngle)?;
                Ok(Expr::Unchanged(vars))
            }
            _ => Ok(Expr::Unchanged(vec![self.unchanged_name()?])),
        }
    }

    fn unchanged_name(&mut self) -> Result<Arc<str>> {
        let span = self.current_span();
        let name = self.expect_ident()?;
        let primed_definition = !self.let_scope.contains(&name)
            && !self.function_names.contains(&name)
            && !self.overrides_here(&name)
            && self.definitions.get(&name).is_some_and(|definition| {
                crate::eval::contains_free_prime_ref(definition, &crate::eval::Definitions::new())
            });
        if primed_definition {
            return Err(primed_unchanged_operand(span));
        }
        Ok(name)
    }

    fn unchanged_names_ahead(&self) -> bool {
        let opened = (0..)
            .take_while(|&n| *self.peek_n(n) == Token::LParen)
            .count();
        let names_end = match self.peek_n(opened) {
            Token::Ident(_) => Some(opened + 1),
            Token::LAngle => self.name_tuple_end(opened + 1),
            _ => None,
        };
        names_end.is_some_and(|end| {
            (end..end + opened).all(|n| *self.peek_n(n) == Token::RParen)
                && !matches!(
                    self.peek_n(end + opened),
                    Token::LParen | Token::LBracket | Token::Dot | Token::Bang | Token::Prime
                )
        })
    }

    fn name_tuple_end(&self, start: usize) -> Option<usize> {
        if *self.peek_n(start) == Token::RAngle {
            return Some(start + 1);
        }
        let mut next = start;
        loop {
            if !matches!(self.peek_n(next), Token::Ident(_)) {
                return None;
            }
            match self.peek_n(next + 1) {
                Token::Comma => next += 2,
                Token::RAngle => return Some(next + 2),
                _ => return None,
            }
        }
    }

    fn parse_unchanged_expression(&mut self) -> Result<Expr> {
        let span = self.current_span();
        let operand = self.parse_prefix_operand()?;
        if crate::eval::contains_free_prime_ref(&operand, &crate::eval::Definitions::new()) {
            return Err(primed_unchanged_operand(span.merge(self.previous_span())));
        }
        Ok(self.unchanged_of(operand))
    }

    fn unchanged_of(&self, operand: Expr) -> Expr {
        match let_values_unfolded(&operand) {
            Expr::Var(name) => Expr::Unchanged(vec![name]),
            Expr::TupleLit(items) => items
                .into_iter()
                .map(|item| self.unchanged_of(item))
                .reduce(|left, right| Expr::And(Box::new(left), Box::new(right)))
                .unwrap_or_else(|| Expr::Unchanged(Vec::new())),
            _ => {
                let primed = crate::substitution::prime_distribute(&operand, &self.constants);
                Expr::Eq(Box::new(primed), Box::new(operand))
            }
        }
    }

    pub(super) fn parse_choose(&mut self) -> Result<Expr> {
        let binder = self.parse_binder()?;
        if *self.peek() == Token::In {
            self.advance();
            let domain = self.parse_bound_domain()?;
            self.expect(Token::Colon)?;
            let declared = self.instances.len();
            let body = self.parse_expr()?;
            self.bind_around(declared..self.instances.len(), &binder.names());
            let (var, domain, body) =
                bind_matching(self, binder, domain, body, Unmatched::Skipped, &mut None)?;
            Ok(Expr::Choose(var, domain, body))
        } else if *self.peek() == Token::Colon {
            self.advance();
            let declared = self.instances.len();
            let body = self.parse_expr()?;
            self.bind_around(declared..self.instances.len(), &binder.names());
            let (var, wrapped) = wrap_binder(self, binder, body)?;
            Ok(Expr::ChooseUnbounded(var, Box::new(wrapped)))
        } else {
            Err(
                ParseError::new(format!("unexpected {} after CHOOSE variable", self.peek()))
                    .with_span(self.current_span())
                    .with_context("`\\in` or `:`", format!("{}", self.peek())),
            )
        }
    }

    pub(super) fn parse_lambda(&mut self) -> Result<Expr> {
        let declared = self.instances.len();
        let mut params = vec![self.expect_ident()?];
        while *self.peek() == Token::Comma {
            self.advance();
            params.push(self.expect_ident()?);
        }
        self.expect(Token::Colon)?;
        let body = self.within_definition(Self::parse_expr)?;
        self.bind_around(declared..self.instances.len(), &params);
        let (params, body) = self.own_scopes(params, body, declared);
        Ok(Expr::Lambda(params, Box::new(body)))
    }

    pub(super) fn parse_quantifier(&mut self, exists: bool) -> Result<Expr> {
        let mut bindings: Vec<(Binder, Expr)> = vec![];
        let mut seen = Vec::new();

        loop {
            let mut binders = Vec::new();
            loop {
                let span = self.current_span();
                let binder = self.parse_binder()?;
                let alone = binders.is_empty() && *self.peek() == Token::In;
                if matches!(binder, Binder::Tuple(_)) && !alone {
                    return Err(tuple_binder_not_alone().with_span(span));
                }
                check_binder_unique(&binder, &mut seen).map_err(|error| error.with_span(span))?;
                binders.push(binder);
                if *self.peek() != Token::Comma {
                    break;
                }
                self.advance();
            }
            self.expect(Token::In)?;
            let domain = self.parse_bound_domain()?;
            for b in binders {
                bindings.push((b, domain.clone()));
            }

            if *self.peek() == Token::Comma {
                self.advance();
            } else {
                break;
            }
        }

        self.expect(Token::Colon)?;
        let declared = self.instances.len();
        let body = self.parse_expr()?;
        self.bind_around(declared..self.instances.len(), &names_of(&bindings));

        let mut result = body;
        let mut later = sets_to_gather(&bindings);
        for (binder, domain) in bindings.into_iter().rev() {
            let (var, domain, body) =
                bind_matching(self, binder, domain, result, Unmatched::Skipped, &mut later)?;
            result = if exists {
                Expr::Exists(var, domain, body)
            } else {
                Expr::Forall(var, domain, body)
            };
        }
        Ok(result)
    }

    pub(super) fn parse_if(&mut self) -> Result<Expr> {
        let cond = self.parse_expr()?;
        self.expect(Token::Then)?;
        let then_br = self.parse_expr()?;
        self.expect(Token::Else)?;
        let else_br = self.parse_expr()?;
        Ok(Expr::If(
            Box::new(cond),
            Box::new(then_br),
            Box::new(else_br),
        ))
    }

    pub(super) fn parse_case(&mut self) -> Result<Expr> {
        let mut branches = Vec::new();
        loop {
            if *self.peek() == Token::Other {
                self.advance();
                self.expect_case_arrow()?;
                let result = self.parse_expr()?;
                branches.push((Expr::Lit(Value::Bool(true)), result));
                break;
            }
            let cond = self.parse_expr()?;
            self.expect_case_arrow()?;
            let result = self.parse_expr()?;
            branches.push((cond, result));
            if self.at_enclosing_bullet() {
                break;
            }
            if *self.peek() == Token::Always {
                self.advance();
            } else if *self.peek() == Token::LBracket {
                self.advance();
                self.expect(Token::RBracket)?;
            } else {
                break;
            }
        }
        Ok(Expr::Case(branches))
    }

    pub(super) fn expect_case_arrow(&mut self) -> Result<()> {
        let span = self.current_span();
        match self.peek() {
            Token::RightArrow | Token::MapsTo => {
                self.advance();
                Ok(())
            }
            t => Err(ParseError::new(format!("unexpected {t} in CASE branch"))
                .with_span(span)
                .with_context("`->` or `|->`", format!("{t}"))),
        }
    }

    /// `LET defs IN body`. From the definition after `a \op b == e` on, the symbol parses
    /// as that operator, also where it is built in or defined at the top level.
    pub(super) fn parse_let(&mut self) -> Result<Expr> {
        let scope_start = self.let_scope.len();
        let instances_start = self.let_instances.len();
        let arities_start = self.let_arities.len();
        let bodies_start = self.let_bodies.len();
        let infix_symbols = self.user_infix_ops.clone();
        let parsed = self.parse_let_parts();
        self.let_scope.truncate(scope_start);
        self.let_instances.truncate(instances_start);
        self.let_arities.truncate(arities_start);
        self.let_bodies.truncate(bodies_start);
        self.user_infix_ops = infix_symbols;
        let (bindings, mut body) = parsed?;

        let no_defs = crate::eval::Definitions::new();
        for (var, binding) in bindings.into_iter().rev() {
            let value = !matches!(binding, Expr::FnDef(..))
                && crate::eval::parameterized_let_op(&binding).is_none();
            let is_primed =
                value && crate::eval::primes_parameter(&body, std::slice::from_ref(&var), &no_defs);
            body = if is_primed && crate::substitution::uses_let_instance(&body) {
                let subs = [(var, binding)];
                let replaced = crate::substitution::substitute_expr(&body, &subs);
                let [(var, binding)] = subs;
                Expr::Let(var, Box::new(binding), Box::new(replaced))
            } else if is_primed {
                crate::substitution::substitute_expr(&body, &[(var, binding)])
            } else {
                Expr::Let(var, Box::new(binding), Box::new(body))
            };
        }

        Ok(body)
    }

    /// The symbol of an infix definition `lhs \op rhs ==` whose `\op` is `offset`
    /// tokens ahead.
    fn infix_definition_at(&self, offset: usize) -> Option<Arc<str>> {
        let symbol = Self::infix_op_name(self.peek_n(offset))?;
        (matches!(self.peek_n(offset + 1), Token::Ident(_))
            && *self.peek_n(offset + 2) == Token::EqEq)
            .then_some(symbol)
    }

    /// The definitions and body of a `LET`. As in SANY, a name is defined or
    /// declared `RECURSIVE` once in it, and every operator declared `RECURSIVE`
    /// is defined there with the arguments it is declared with.
    fn parse_let_parts(&mut self) -> Result<(LetBindings, Expr)> {
        let start = self.pos;
        let instances_before = self.instances.len();
        let mut bindings = Vec::new();
        let mut defined: Vec<Arc<str>> = Vec::new();
        let mut declared: Vec<(Arc<str>, usize, Span)> = Vec::new();
        let mut recursive_from: Vec<(Arc<str>, usize)> = Vec::new();

        loop {
            if *self.peek() == Token::Recursive {
                self.advance();
                for (name, arity, span) in self.parse_recursive_declaration()? {
                    if defined.contains(&name) || declared.iter().any(|(other, ..)| *other == name)
                    {
                        let symbol = crate::ast::name_shown(&name);
                        return Err(ParseError::new(format!(
                            "multiple declarations or definitions for symbol {symbol}"
                        ))
                        .with_span(span));
                    }
                    recursive_from.push((name.clone(), self.instances.len()));
                    declared.push((name, arity, span));
                }
                if *self.peek() == Token::Def {
                    break;
                }
                continue;
            }

            let name_span = self.current_span();
            let var = self.expect_ident()?;
            if let Some(arity) = self.let_definition_arity() {
                if defined.contains(&var) {
                    return Err(ParseError::new(format!(
                        "operator {var} already defined or declared"
                    ))
                    .with_span(name_span));
                }
                if declared
                    .iter()
                    .any(|(name, declared_arity, _)| *name == var && *declared_arity != arity)
                {
                    return Err(ParseError::new(format!(
                        "definition of {var} has different arity than its RECURSIVE declaration"
                    ))
                    .with_span(name_span));
                }
                defined.push(var.clone());
                self.let_arities.push((var.clone(), arity));
            }

            if let Some(key) = self.infix_definition_at(0) {
                if defined.contains(&key) {
                    return Err(ParseError::new(format!(
                        "operator {} already defined or declared",
                        crate::ast::name_shown(&key)
                    ))
                    .with_span(name_span));
                }
                defined.push(key.clone());
                self.advance();
                let rhs = self.expect_ident()?;
                self.expect(Token::EqEq)?;
                let before = self.instances.len();
                let start = self.pos;
                let body = self.within_definition(Self::parse_expr)?;
                self.bind_around(before..self.instances.len(), &[var.clone(), rhs.clone()]);
                self.let_bodies.push((
                    key.clone(),
                    DefinitionBody {
                        params: vec![var.clone(), rhs.clone()],
                        start,
                        end: self.pos,
                    },
                ));
                self.let_scope.push(key.clone());
                self.slash_defined |= Self::is_slash(&key);
                self.user_infix_ops.insert(key.clone());
                let params = Expr::TupleLit(vec![Expr::Var(var), Expr::Var(rhs)]);
                bindings.push((
                    key,
                    Expr::Let("_params".into(), Box::new(params), Box::new(body)),
                ));
            } else if *self.peek() == Token::LBracket {
                self.advance();
                let binders = self.within_definition(Self::parse_function_binders)?;
                self.expect(Token::RBracket)?;
                self.expect(Token::EqEq)?;
                let before = self.instances.len();
                let body = self.within_definition(Self::parse_expr)?;
                self.bind_around(before..self.instances.len(), std::slice::from_ref(&var));
                let fn_def = self.function_of(binders, body, before)?;
                self.let_scope.push(var.clone());
                bindings.push((var, fn_def));
            } else if *self.peek() == Token::LParen {
                self.advance();
                let params = self.parse_operator_params()?;
                self.expect(Token::RParen)?;
                self.expect(Token::EqEq)?;
                if *self.peek() == Token::Instance {
                    self.with_infix_params(&params.clone(), true, |parser| {
                        parser.parse_let_instance(var, params)
                    })?;
                } else {
                    let start = self.pos;
                    let before = self.instances.len();
                    let body = self.with_infix_params(&params, true, |parser| {
                        parser.within_definition(Self::parse_expr)
                    })?;
                    self.bind_around(before..self.instances.len(), &params);
                    self.let_bodies.push((
                        var.clone(),
                        DefinitionBody {
                            params: params.clone(),
                            start,
                            end: self.pos,
                        },
                    ));
                    let fn_val = Expr::TupleLit(params.into_iter().map(Expr::Var).collect());
                    self.let_scope.push(var.clone());
                    bindings.push((
                        var,
                        Expr::Let("_params".into(), Box::new(fn_val), Box::new(body)),
                    ));
                }
            } else if *self.peek() == Token::EqEq && *self.peek_n(1) == Token::Instance {
                self.advance();
                self.parse_let_instance(var, Vec::new())?;
            } else {
                self.expect(Token::EqEq)?;
                let start = self.pos;
                let binding = self.within_definition(Self::parse_expr)?;
                self.let_bodies.push((
                    var.clone(),
                    DefinitionBody {
                        params: Vec::new(),
                        start,
                        end: self.pos,
                    },
                ));
                self.let_scope.push(var.clone());
                bindings.push((var, binding));
            }

            if *self.peek() == Token::Def {
                break;
            }

            if *self.peek() == Token::Recursive {
                continue;
            }

            if let Token::Ident(_) = self.peek()
                && (matches!(
                    self.peek_n(1),
                    Token::EqEq | Token::LBracket | Token::LParen
                ) || self.infix_definition_at(1).is_some())
            {
                continue;
            }

            break;
        }

        if let Some((name, _, span)) = declared.iter().find(|(name, ..)| !defined.contains(name)) {
            let symbol = crate::ast::name_shown(name);
            return Err(ParseError::new(format!(
                "symbol {symbol} declared in RECURSIVE statement but not defined"
            ))
            .with_span(*span));
        }

        self.expect(Token::Def)?;
        let body = self.parse_expr()?;
        for (name, before) in recursive_from {
            self.bind_around(before..self.instances.len(), &[name]);
        }
        let recursive: Vec<Arc<str>> = declared.into_iter().map(|(name, ..)| name).collect();
        let uses = |expr: &Expr, name: &Arc<str>| self.uses_in_let(expr, name);
        let (bindings, body, renames) =
            crate::substitution::naming_forward_uses(bindings, body, &recursive, start, &uses);
        let renamed: Vec<Arc<str>> = bindings.iter().map(|(name, _)| name.clone()).collect();
        for instance in &mut self.instances[instances_before..] {
            for (_, with) in &mut instance.substitutions {
                *with = crate::substitution::substitute_expr(with, &renames);
            }
        }
        if !renames.is_empty() {
            self.bind_around(instances_before..self.instances.len(), &renamed);
        }
        Ok((bindings, body))
    }

    /// Whether `expr` uses the `LET` operator `name`, also in what it primes or through the
    /// `WITH` of an instance.
    fn uses_in_let(&self, expr: &Expr, name: &Arc<str>) -> bool {
        crate::substitution::uses_operator(expr, name)
            || self.let_instances.iter().any(|(_, alias)| {
                crate::substitution::uses_operator(expr, alias)
                    && self.instances.iter().any(|instance| {
                        instance.alias.as_ref() == Some(alias)
                            && instance
                                .substitutions
                                .iter()
                                .any(|(_, with)| self.uses_in_let(with, name))
                    })
            })
    }

    /// The argument count of the `LET` definition whose name was just read: the
    /// parameters of `Op(a, b) ==`, none for `Op ==` and `f[x \in S] ==`, and
    /// `None` for an infix definition.
    fn let_definition_arity(&self) -> Option<usize> {
        match self.peek() {
            Token::LParen => {
                let close = self.closing_bracket(self.pos)?;
                Some(self.top_level_items(self.pos + 1, close))
            }
            _ if self.infix_definition_at(0).is_some() => None,
            _ => Some(0),
        }
    }

    fn parse_let_instance(&mut self, name: Arc<str>, params: Vec<Arc<str>>) -> Result<()> {
        let span = self.current_span();
        self.expect(Token::Instance)?;
        let alias = self.fresh_instance_alias(&name);
        let before = self.instances.len();
        let instance =
            self.within_definition(|parser| parser.parse_instance(Some(alias.clone()), params))?;
        self.bind_around(before..self.instances.len(), &instance.params);
        let declared = self.let_instance_alias(&name).is_some()
            || self
                .instances
                .iter()
                .any(|declared| declared.alias.as_ref() == Some(&name));
        if declared {
            self.warnings.push(crate::span::Spanned::new(
                format!("multiple definitions of the instance `{name}`; the first one applies"),
                span,
            ));
            return Ok(());
        }
        self.instances.push(instance);
        self.let_scope.push(name.clone());
        self.let_instances.push((name, alias));
        Ok(())
    }

    /// The operators a `RECURSIVE` statement declares, each with its argument
    /// count and where it is named.
    pub(super) fn parse_recursive_declaration(&mut self) -> Result<Vec<(Arc<str>, usize, Span)>> {
        let mut declared = Vec::new();
        loop {
            let span = self.current_span();
            let symbol = self.infix_param();
            let name = match &symbol {
                Some(symbol) => {
                    self.pos += 3;
                    self.slash_defined |= Self::is_slash(symbol);
                    self.user_infix_ops.insert(symbol.clone());
                    symbol.clone()
                }
                None => self.expect_ident()?,
            };
            self.recursive_names.insert(name.clone());
            let arity = match self.peek() {
                _ if symbol.is_some() => 2,
                Token::LParen => {
                    let close = self.closing_bracket(self.pos).ok_or_else(|| {
                        ParseError::new("unclosed `(` in RECURSIVE declaration")
                            .with_span(self.current_span())
                    })?;
                    let arity = self.top_level_items(self.pos + 1, close);
                    self.pos = close + 1;
                    arity
                }
                _ => 0,
            };
            declared.push((name, arity, span));
            if *self.peek() != Token::Comma {
                break;
            }
            self.advance();
        }
        Ok(declared)
    }

    /// Notes that `names` are bound around the instances `declared`, by their place among
    /// those declared so far. One that a selector declared again is written elsewhere.
    pub(super) fn bind_around(&mut self, declared: std::ops::Range<usize>, names: &[Arc<str>]) {
        let start = declared.start;
        for instance in &self.instances[declared] {
            let before = self.declared_before.get(&instance.site);
            if before.is_some_and(|before| *before < start) {
                continue;
            }
            let bound = self.written_names.bound.entry(instance.site).or_default();
            bound.extend(names.iter().cloned());
        }
    }

    pub(super) fn parse_instance(
        &mut self,
        alias: Option<Arc<str>>,
        params: Vec<Arc<str>>,
    ) -> Result<InstanceDecl> {
        let site = self.source.line_char_col(self.current_span().start);
        self.declared_before.insert(site, self.instances.len());
        let name = self.expect_ident()?;
        let module_name = self.module_reference(name);
        let mut substitutions = Vec::new();
        if *self.peek() == Token::With {
            self.advance();
            loop {
                let param = match Self::infix_op_name(self.peek()) {
                    Some(symbol) => {
                        self.advance();
                        symbol
                    }
                    None => self.expect_ident()?,
                };
                self.expect(Token::LeftArrow)?;
                let expr = self.parse_substitution()?;
                substitutions.push((param, expr));
                if *self.peek() != Token::Comma {
                    break;
                }
                self.advance();
            }
        }
        let targets = substitutions.iter().map(|(target, _)| target.clone());
        self.written_names.targets.insert(site, targets.collect());
        let bound = self.written_names.bound.entry(site).or_default();
        bound.extend(self.let_scope.iter().cloned());
        Ok(InstanceDecl {
            alias,
            params,
            module_name,
            substitutions,
            local: false,
            site,
        })
    }

    pub(super) fn parse_except_updates(&mut self) -> Result<Vec<(Vec<Expr>, Expr)>> {
        let mut updates = vec![self.parse_single_except_update()?];
        while *self.peek() == Token::Comma {
            self.advance();
            updates.push(self.parse_single_except_update()?);
        }
        Ok(updates)
    }

    pub(super) fn parse_single_except_update(&mut self) -> Result<(Vec<Expr>, Expr)> {
        self.expect(Token::Bang)?;
        let mut keys = Vec::new();
        loop {
            if *self.peek() == Token::Dot {
                self.advance();
                let field = self.expect_ident()?;
                keys.push(Expr::Lit(Value::Str(field)));
            } else if *self.peek() == Token::LBracket {
                self.advance();
                keys.push(self.parse_arguments()?);
                self.expect(Token::RBracket)?;
            } else {
                break;
            }
        }
        if keys.is_empty() {
            return Err(
                ParseError::new(format!("unexpected {} in EXCEPT update", self.peek()))
                    .with_span(self.current_span())
                    .with_context("`.` or `[`", format!("{}", self.peek())),
            );
        }
        self.expect(Token::Eq)?;
        let val = self.parse_new_value()?;
        Ok((keys, val))
    }
}

fn primed_unchanged_operand(span: Span) -> ParseError {
    ParseError::new("UNCHANGED applies to an expression of the current state; it cannot be primed")
        .with_span(span)
}

fn let_values_unfolded(expr: &Expr) -> Expr {
    match expr {
        Expr::Let(name, binding, body)
            if !matches!(binding.as_ref(), Expr::FnDef(..))
                && crate::eval::parameterized_let_op(binding).is_none() =>
        {
            let_values_unfolded(&crate::substitution::substitute_expr(
                body,
                &[(name.clone(), binding.as_ref().clone())],
            ))
        }
        other => other.clone(),
    }
}
