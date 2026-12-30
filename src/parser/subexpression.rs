//! Subexpression names: `Op!2`, `Op(a)!1!<<`, `Q!(e)!1`, `Op!lab`, as SANY
//! reads them. The parser inlines definitions, so a name is resolved against the
//! tokens of the definition body it selects from: they are read again for the
//! operands of the operator at the top of each selected part, numbered as in
//! SANY's semantic tree, and the part finally selected is parsed as an
//! expression of its own.

use std::sync::Arc;

use crate::ast::{Expr, Selection, Selector, Value, name_shown};
use crate::lexer::Token;
use crate::span::{Span, Spanned};

use super::error::{ParseError, Result};
use super::lexing::Parser;
use super::precedence::{self, Fixity};

/// Where the body of an operator definition is written: the tokens from `start`
/// to `end`, and the operator's parameters.
#[derive(Clone, Debug)]
pub(crate) struct DefinitionBody {
    pub(super) params: Vec<Arc<str>>,
    pub(super) start: usize,
    pub(super) end: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Range {
    start: usize,
    end: usize,
}

impl Range {
    fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }
}

/// An operand of an expression, as a subexpression name selects it.
#[derive(Clone, Debug)]
enum Operand {
    Tokens(Range),
    /// The arguments of `f[a, b]`, one tuple.
    Tuple(Vec<Range>),
    /// The field name of `r.f`, a string.
    Field(Arc<str>),
    /// The subscript of `WF_vars(A)`, written into the operator's name.
    Name(Arc<str>, Span),
    /// One arm of a `CASE`: its guard, `None` for `OTHER`, and its value.
    Arm(Option<Range>, Range),
}

/// The names a construct binds and the expression they are bound in.
#[derive(Clone, Debug)]
struct Bound {
    names: Vec<Arc<str>>,
    body: Range,
}

/// The operator at the top of an expression: its operands in SANY's order, the
/// body of the names it binds, and the definitions of a `LET`, which stay in
/// scope of its one operand.
#[derive(Clone, Debug, Default)]
struct Node {
    operands: Vec<Operand>,
    bound: Option<Bound>,
    definitions: Option<Range>,
    literal: bool,
    except: bool,
}

impl Node {
    fn of(operands: Vec<Operand>) -> Self {
        Self {
            operands,
            ..Self::default()
        }
    }

    fn tokens(ranges: impl IntoIterator<Item = Range>) -> Self {
        Self::of(ranges.into_iter().map(Operand::Tokens).collect())
    }
}

/// The part a subexpression name selects, with what it is read in: the `LET`
/// definitions around it and the names bound around it that its selectors give
/// arguments for.
struct Selected {
    operand: Operand,
    definitions: Vec<Range>,
    names: Vec<Arc<str>>,
}

#[derive(Clone, Copy, Debug)]
enum Element {
    Operand(Range),
    Prefix(usize),
    Infix(usize),
}

enum Tree {
    Operand(Range),
    Prefix(usize, Box<Tree>),
    /// An infix operator at the token given and its operands: two, or every
    /// factor of a chain of `\X`, which SANY reads as one operator.
    Infix(usize, Vec<Tree>),
}

impl Tree {
    fn range(&self) -> Range {
        match self {
            Tree::Operand(range) => *range,
            Tree::Prefix(at, operand) => Range::new(*at, operand.range().end),
            Tree::Infix(at, operands) => Range::new(
                operands.first().map_or(*at, |first| first.range().start),
                operands.last().map_or(*at + 1, |last| last.range().end),
            ),
        }
    }
}

/// Where the body of a label starts, the label's name and its parameters.
struct Label {
    name: Arc<str>,
    params: Vec<Arc<str>>,
    body_start: usize,
}

/// A selection of a label: its body, its parameters and the `LET` definitions
/// around it.
struct FoundLabel {
    body: Range,
    params: Vec<Arc<str>>,
    definitions: Vec<Range>,
}

fn failed() -> ParseError {
    ParseError::new(
        "subexpression selection failed, probably due to an error in the selected expression",
    )
}

fn nonexistent(selector: &str) -> ParseError {
    ParseError::new(format!("nonexistent operand specified by `{selector}`"))
}

impl Parser {
    /// Whether `!` and a subexpression selector follow: a number, `<<`, `>>`,
    /// `(`, `@`, or, where `labels` holds, a label name.
    pub(super) fn at_selector(&self, labels: bool) -> bool {
        *self.peek() == Token::Bang
            && match self.peek_n(1) {
                Token::Int(_) | Token::LAngle | Token::RAngle | Token::LParen | Token::At => true,
                Token::Ident(_) => labels,
                _ => false,
            }
    }

    /// Whether a subexpression name may select from the definition `name` by
    /// label: it is an operator defined here, in a `LET` or at the top level.
    pub(super) fn selects_by_label(&self, name: &Arc<str>) -> bool {
        self.let_body(name).is_some() || self.definition_bodies.contains_key(name)
    }

    fn let_body(&self, name: &Arc<str>) -> Option<&DefinitionBody> {
        self.let_bodies
            .iter()
            .rev()
            .find(|(defined, _)| defined == name)
            .map(|(_, body)| body)
    }

    /// The selectors from the `!` at the current token on, each with the
    /// arguments written with it.
    fn parse_selectors(&mut self, labels: bool) -> Result<Vec<(Selector, Vec<Expr>)>> {
        let mut selectors = Vec::new();
        while self.at_selector(labels) {
            self.advance();
            let span = self.current_span();
            let selector = match self.advance() {
                Token::Int(index) => (
                    Selector::Operand(usize::try_from(index).unwrap_or_default()),
                    Vec::new(),
                ),
                Token::LAngle => (Selector::Operand(1), Vec::new()),
                Token::RAngle => (Selector::Second, Vec::new()),
                Token::LParen => {
                    let arguments = self.parse_selector_arguments()?;
                    (Selector::Bound(arguments.len()), arguments)
                }
                Token::Ident(label) => {
                    let arguments = match *self.peek() == Token::LParen {
                        true => {
                            self.advance();
                            self.parse_selector_arguments()?
                        }
                        false => Vec::new(),
                    };
                    (Selector::Label(label, arguments.len()), arguments)
                }
                _ => {
                    return Err(ParseError::new(
                        "the subexpression selector `!@` is not supported",
                    )
                    .with_span(span));
                }
            };
            selectors.push(selector);
        }
        Ok(selectors)
    }

    /// The arguments of `!(e1, ..., ek)` after its `(`, through the `)`.
    fn parse_selector_arguments(&mut self) -> Result<Vec<Expr>> {
        let mut arguments = vec![self.parse_argument()?];
        while *self.peek() == Token::Comma {
            self.advance();
            arguments.push(self.parse_argument()?);
        }
        self.expect(Token::RParen)?;
        Ok(arguments)
    }

    /// The subexpression named by `name`, applied to `arguments`, and the
    /// selectors at the current token. A definition of this module is read here;
    /// one this module takes from a module it extends is a call of the
    /// definition [`Selection::name`], which that module adds when it is parsed
    /// with the selection requested.
    ///
    /// One of a module around this nested one is read as it is there. That module defines the
    /// selection too, because it does not know whether the nested one refers to it when an
    /// instance of it is made.
    pub(super) fn select_subexpression(
        &mut self,
        name: Arc<str>,
        name_span: Span,
        arguments: Vec<Expr>,
    ) -> Result<Expr> {
        let labels = self.selects_by_label(&name);
        let written = self.parse_selectors(labels)?;
        let selectors: Vec<Selector> = written
            .iter()
            .map(|(selector, _)| selector.clone())
            .collect();
        let selector_arguments = written.into_iter().flat_map(|(_, arguments)| arguments);
        let in_let = self.let_body(&name).cloned();
        let body = in_let
            .clone()
            .or_else(|| self.definition_bodies.get(&name).cloned());
        let Some(body) = body else {
            let declared = self.variables.contains(&name)
                || self.constants.contains(&name)
                || self.let_scope.contains(&name)
                || self.definitions.contains_key(&name)
                || self.fn_definitions.contains_key(&name);
            if declared {
                return Err(ParseError::new(format!(
                    "cannot take subexpression of `{}`",
                    name_shown(&name)
                ))
                .with_span(name_span));
            }
            let selection = Selection {
                base: name,
                selectors,
                qualified: false,
            };
            let arguments: Vec<Expr> = arguments.into_iter().chain(selector_arguments).collect();
            let call = match arguments.is_empty() {
                true => Expr::Var(selection.name()),
                false => Expr::FnCall(selection.name(), arguments),
            };
            let site = self.source.line_char_col(name_span.start);
            self.selection_requests.entry(selection).or_insert(site);
            return Ok(call);
        };
        if body.params.len() != arguments.len() {
            return Err(ParseError::new(format!(
                "the operator {} requires {} arguments",
                name_shown(&name),
                body.params.len()
            ))
            .with_span(name_span));
        }
        let is_around = in_let.is_none() && self.is_defined_around(&name);
        let selected = if is_around {
            self.select_around(&Selection {
                base: name,
                selectors,
                qualified: false,
            })
        } else {
            self.selected_definition(&body, &selectors, in_let.is_none())
        };
        let (params, selected) = selected.map_err(|error| match error.span {
            Some(_) => error,
            None => error.with_span(name_span),
        })?;
        let arguments: Vec<Expr> = arguments.into_iter().chain(selector_arguments).collect();
        Ok(match params.is_empty() {
            true => selected,
            false => self.inline_call(&params, &selected, arguments),
        })
    }

    /// Whether the definition `name` is written in a module around this nested one.
    pub(super) fn is_defined_around(&self, name: &str) -> bool {
        self.definition_bodies
            .get(name)
            .is_some_and(|body| body.start < self.enclosing.until)
    }

    /// `selection` of a definition that a module around this nested one writes, as that module
    /// reads it. It stays a reference to the definition [`Selection::name`] there if it uses a
    /// name that means something else here.
    fn select_around(&mut self, selection: &Selection) -> Result<(Vec<Arc<str>>, Expr)> {
        let (params, selected) = self.read_around(selection)?;
        let name = selection.name();
        self.refer_to_selection_around(selection.clone());
        let is_referred = super::spec::uses_one_of(&selected, &self.enclosing.clashing);
        if is_referred {
            let (params, body) = self.rename_overridden(&params, &selected);
            let definition = crate::ast::ReferredDefinition {
                params,
                body: std::sync::Arc::new(body),
                other_names: self.enclosing.clashing.clone(),
            };
            self.enclosing.referred.insert(name.clone(), definition);
        }
        let selected = match (is_referred, params.is_empty()) {
            (false, _) => selected,
            (true, true) => Expr::Var(name),
            (true, false) => Expr::FnCall(name, params.iter().cloned().map(Expr::Var).collect()),
        };
        Ok((params, selected))
    }

    fn read_around(&mut self, selection: &Selection) -> Result<(Vec<Arc<str>>, Expr)> {
        let Some(around) = self.enclosing.parser.clone() else {
            return self.read_selection(selection);
        };
        let mut around = Parser::clone(&around);
        around.fresh_counter = self.fresh_counter;
        around.owned_names = self.owned_names;
        let declared = around.instances.len();
        let read = match around.is_defined_around(&selection.base) {
            true => around.select_around(selection),
            false => around.read_selection(selection),
        };
        self.fresh_counter = around.fresh_counter;
        self.owned_names = around.owned_names;
        self.instances.extend(around.instances.drain(declared..));
        read
    }

    fn read_selection(&mut self, selection: &Selection) -> Result<(Vec<Arc<str>>, Expr)> {
        self.selection_definition(selection).unwrap_or_else(|| {
            let shown = name_shown(&selection.base);
            Err(ParseError::new(format!(
                "cannot take subexpression of `{shown}`"
            )))
        })
    }

    /// Declares `selection`, whose base a module around this nested one defines, as a definition
    /// that it has from there.
    pub(super) fn refer_to_selection_around(&mut self, selection: Selection) {
        self.enclosing.definitions.insert(selection.name());
        self.selections_around.insert(selection);
    }

    /// The subexpression of `operator` of `instance` named by the selectors at
    /// the current token: a call of the definition [`Selection::name`] of the
    /// instance, which its module adds when it is parsed with the selection
    /// requested.
    pub(super) fn select_instance_subexpression(
        &mut self,
        instance: &Expr,
        operator: &Arc<str>,
        arguments: &[Expr],
    ) -> Result<Expr> {
        let site = self.source.line_char_col(self.current_span().start);
        let written = self.parse_selectors(false)?;
        let selection = Selection {
            base: operator.clone(),
            selectors: written
                .iter()
                .map(|(selector, _)| selector.clone())
                .collect(),
            qualified: true,
        };
        let arguments = arguments
            .iter()
            .cloned()
            .chain(written.into_iter().flat_map(|(_, arguments)| arguments))
            .collect();
        let call = Expr::QualifiedCall(Box::new(instance.clone()), selection.name(), arguments);
        self.selection_requests.entry(selection).or_insert(site);
        Ok(call)
    }

    /// The subexpression `selection` names in a module that defines its base,
    /// as a definition taking the base's parameters and then one per argument of
    /// its selectors; `None` when the module does not define the base.
    pub(super) fn selection_definition(
        &mut self,
        selection: &Selection,
    ) -> Option<Result<(Vec<Arc<str>>, Expr)>> {
        let body = self.definition_bodies.get(&selection.base)?.clone();
        Some(self.selected_definition(&body, &selection.selectors, true))
    }

    /// The part of `body` that `selectors` name, read in the scope of the
    /// definition it belongs to: a definition written after it does not capture
    /// its parameters or bound names, as it does not in SANY.
    fn selected_definition(
        &mut self,
        body: &DefinitionBody,
        selectors: &[Selector],
        top_level: bool,
    ) -> Result<(Vec<Arc<str>>, Expr)> {
        let selected = self.select(Range::new(body.start, body.end), selectors)?;
        let later: Vec<Arc<str>> = self
            .definition_bodies
            .iter()
            .filter(|(_, later)| later.start > body.start)
            .map(|(name, _)| name.clone())
            .collect();
        let hidden_definitions: Vec<_> = later
            .iter()
            .filter_map(|name| self.definitions.remove_entry(name))
            .collect();
        let hidden_functions: Vec<_> = later
            .iter()
            .filter_map(|name| self.fn_definitions.remove_entry(name))
            .collect();
        let declared = self.instances.len();
        let params: Vec<Arc<str>> = body.params.iter().chain(&selected.names).cloned().collect();
        let expr = self.with_infix_params(&params, !top_level, |parser| {
            parser.parse_selected(&selected, top_level)
        });
        self.definitions.extend(hidden_definitions);
        self.fn_definitions.extend(hidden_functions);
        let expr = expr?;
        Ok(self.own_scopes(params, expr, declared))
    }

    fn select(&self, body: Range, selectors: &[Selector]) -> Result<Selected> {
        let mut selected = Selected {
            operand: Operand::Tokens(body),
            definitions: Vec::new(),
            names: Vec::new(),
        };
        for selector in selectors {
            match selector {
                Selector::Operand(_) | Selector::Second => {
                    let (index, written) = match selector {
                        Selector::Operand(index) => (*index, format!("argument selector {index}")),
                        _ => (2, ">>".to_string()),
                    };
                    if matches!(selected.operand, Operand::Arm(None, _)) && index == 1 {
                        return Err(ParseError::new("selecting OTHER in a CASE statement"));
                    }
                    let node = self.operand_node(&selected.operand)?;
                    if node.literal {
                        return Err(ParseError::new(
                            "selecting subexpression of expression that has none",
                        ));
                    }
                    if node.except && index > 1 {
                        return Err(ParseError::new(
                            "selecting subexpression of an EXCEPT is not supported, as in SANY",
                        ));
                    }
                    let operand = index
                        .checked_sub(1)
                        .filter(|_| *selector != Selector::Second || node.operands.len() == 2)
                        .and_then(|position| node.operands.get(position))
                        .ok_or_else(|| nonexistent(&written))?;
                    selected.definitions.extend(node.definitions);
                    selected.operand = operand.clone();
                }
                Selector::Bound(count) => {
                    let node = self.operand_node(&selected.operand)?;
                    let bound = node.bound.ok_or_else(|| nonexistent("!(...)"))?;
                    if bound.names.len() != *count {
                        return Err(ParseError::new(format!(
                            "selector with {count} argument(s) used for quantifier with {} bound identifier(s)",
                            bound.names.len()
                        )));
                    }
                    selected.names.extend(bound.names);
                    selected.operand = Operand::Tokens(bound.body);
                }
                Selector::Label(name, count) => {
                    let Operand::Tokens(range) = selected.operand else {
                        return Err(ParseError::new(format!("cannot find label `{name}`")));
                    };
                    let found = self
                        .find_label(range, name, &mut Vec::new())
                        .ok_or_else(|| ParseError::new(format!("cannot find label `{name}`")))?;
                    if found.params.len() != *count {
                        return Err(ParseError::new(format!(
                            "the label {name} takes {} arguments",
                            found.params.len()
                        )));
                    }
                    selected.definitions.extend(found.definitions);
                    selected.names.extend(found.params);
                    selected.operand = Operand::Tokens(found.body);
                }
            }
        }
        Ok(selected)
    }

    /// The selected part as an expression, read with the `LET` definitions
    /// around it; one of a top-level definition is read outside the `LET`s
    /// around the subexpression name.
    fn parse_selected(&mut self, selected: &Selected, top_level: bool) -> Result<Expr> {
        let definitions: Vec<Spanned<Token>> = selected
            .definitions
            .iter()
            .flat_map(|range| self.tokens[range.start..range.end].iter().cloned())
            .collect();
        let parse = |parser: &mut Self, part: Vec<Spanned<Token>>| {
            parser.parse_tokens(definitions.iter().cloned().chain(part).collect(), top_level)
        };
        match &selected.operand {
            Operand::Tokens(range) => parse(self, self.tokens_of(*range)),
            Operand::Tuple(ranges) => ranges
                .iter()
                .map(|range| parse(self, self.tokens_of(*range)))
                .collect::<Result<Vec<_>>>()
                .map(Expr::TupleLit),
            Operand::Field(field) => Ok(Expr::Lit(Value::Str(field.clone()))),
            Operand::Name(name, span) => {
                let token = match name.as_ref() {
                    "TRUE" => Token::True,
                    "FALSE" => Token::False,
                    _ => Token::Ident(name.clone()),
                };
                parse(self, vec![Spanned::new(token, *span)])
            }
            Operand::Arm(..) => Err(ParseError::new("a CASE arm is not an expression")),
        }
    }

    /// What `parse` returns when the infix symbols among `params` are the parameters of the
    /// definition it reads, together with those of the definitions around it when it is
    /// `nested` in them.
    pub(super) fn with_infix_params<T>(
        &mut self,
        params: &[Arc<str>],
        nested: bool,
        parse: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let outside = self.infix_params.clone();
        let around = outside.iter().filter(|_| nested);
        let own = params
            .iter()
            .filter(|param| crate::ast::infix_symbol(param).is_some());
        self.infix_params = around.chain(own).cloned().collect();
        let parsed = parse(self);
        self.infix_params = outside;
        parsed
    }

    fn tokens_of(&self, range: Range) -> Vec<Spanned<Token>> {
        self.tokens[range.start..range.end].to_vec()
    }

    /// `tokens` parsed as one whole expression, in the scope of the definitions
    /// of the module, and of the `LET` around the current token unless
    /// `top_level`.
    fn parse_tokens(&mut self, mut tokens: Vec<Spanned<Token>>, top_level: bool) -> Result<Expr> {
        let end = tokens.last().map_or(Span::empty(), |token| token.span);
        tokens.push(Spanned::new(Token::Eof, end));
        let tokens = std::mem::replace(&mut self.tokens, tokens);
        let pos = std::mem::replace(&mut self.pos, 0);
        let list_cols = std::mem::take(&mut self.list_col_stack);
        let segments = std::mem::take(&mut self.operator_segments);
        let call_arguments = self.call_arguments.take();
        let scope = top_level.then(|| {
            (
                std::mem::take(&mut self.let_scope),
                std::mem::take(&mut self.let_instances),
                std::mem::take(&mut self.let_arities),
                std::mem::take(&mut self.let_bodies),
            )
        });
        let warnings = self.warnings.len();
        let written_names = std::mem::take(&mut self.written_names);
        let declared_before = std::mem::take(&mut self.declared_before);
        let parsed = self.parse_expr();
        self.written_names = written_names;
        self.declared_before = declared_before;
        let complete = *self.peek() == Token::Eof;
        self.warnings.truncate(warnings);
        if let Some((let_scope, let_instances, let_arities, let_bodies)) = scope {
            self.let_scope = let_scope;
            self.let_instances = let_instances;
            self.let_arities = let_arities;
            self.let_bodies = let_bodies;
        }
        self.call_arguments = call_arguments;
        self.operator_segments = segments;
        self.list_col_stack = list_cols;
        self.pos = pos;
        self.tokens = tokens;
        match (parsed, complete) {
            (Ok(expr), true) => Ok(expr),
            _ => Err(failed()),
        }
    }

    fn token(&self, index: usize) -> &Token {
        self.tokens
            .get(index)
            .map_or(&Token::Eof, |token| &token.value)
    }

    fn column_at(&self, index: usize) -> u32 {
        self.tokens
            .get(index)
            .map_or(0, |token| self.column_of(token.span.start))
    }

    fn closing(&self, open: usize, end: usize) -> Result<usize> {
        self.closing_bracket(open)
            .filter(|close| *close < end)
            .ok_or_else(failed)
    }

    fn operand_node(&self, operand: &Operand) -> Result<Node> {
        match operand {
            Operand::Tokens(range) => self.node(*range),
            Operand::Tuple(ranges) => Ok(Node::tokens(ranges.iter().copied())),
            Operand::Field(_) | Operand::Name(..) => Ok(Node {
                literal: true,
                ..Node::default()
            }),
            Operand::Arm(guard, value) => Ok(Node::tokens([guard.unwrap_or(*value), *value])),
        }
    }

    /// The label written at `at`, `lab ::` or `lab(p, q) ::`.
    fn label_at(&self, at: usize) -> Option<Label> {
        let Token::Ident(name) = self.token(at) else {
            return None;
        };
        match self.token(at + 1) {
            Token::LabelSep => Some(Label {
                name: name.clone(),
                params: Vec::new(),
                body_start: at + 2,
            }),
            Token::LParen => {
                let mut params = Vec::new();
                let mut next = at + 2;
                loop {
                    let Token::Ident(param) = self.token(next) else {
                        return None;
                    };
                    params.push(param.clone());
                    match self.token(next + 1) {
                        Token::Comma => next += 2,
                        Token::RParen => break,
                        _ => return None,
                    }
                }
                (*self.token(next + 2) == Token::LabelSep).then(|| Label {
                    name: name.clone(),
                    params,
                    body_start: next + 3,
                })
            }
            _ => None,
        }
    }

    fn without_parens(&self, mut range: Range) -> Range {
        while range.end > range.start + 1
            && *self.token(range.start) == Token::LParen
            && self.closing_bracket(range.start) == Some(range.end - 1)
        {
            range = Range::new(range.start + 1, range.end - 1);
        }
        range
    }

    /// `range` without the parentheses around it and the labels it starts with,
    /// which name the expression but are not operators of it.
    fn unwrapped(&self, range: Range) -> Range {
        let mut range = self.without_parens(range);
        while let Some(label) = self.label_at(range.start) {
            range = self.without_parens(Range::new(label.body_start, range.end));
        }
        range
    }

    /// The operator at the top of the expression held by `range`.
    fn node(&self, range: Range) -> Result<Node> {
        let range = self.unwrapped(range);
        if range.start >= range.end {
            return Err(failed());
        }
        let elements = self.elements(range)?;
        let mut position = 0;
        let tree = self.climb(&elements, &mut position, 0)?;
        if position != elements.len() {
            return Err(failed());
        }
        match tree {
            Tree::Operand(range) => self.operand_expression_node(range),
            Tree::Prefix(_, operand) => Ok(Node::tokens([operand.range()])),
            Tree::Infix(_, operands) => Ok(Node::tokens(operands.iter().map(Tree::range))),
        }
    }

    /// The operands and operators at the top of `range`, left to right.
    fn elements(&self, range: Range) -> Result<Vec<Element>> {
        let mut elements = Vec::new();
        let mut at = range.start;
        let mut operand_expected = true;
        while at < range.end {
            let token = self.token(at);
            if !operand_expected {
                precedence::operator(token, Fixity::Infix).ok_or_else(failed)?;
                elements.push(Element::Infix(at));
                at += 1;
                operand_expected = true;
                continue;
            }
            let end = match token {
                _ if self.label_at(at).is_some() => range.end,
                _ if self.infix_call_at(at, range.end) => self.closing(at + 1, range.end)? + 1,
                Token::And | Token::Or => self.list_end(at, range.end),
                _ if precedence::operator(token, Fixity::Prefix).is_some() => {
                    elements.push(Element::Prefix(at));
                    at += 1;
                    continue;
                }
                Token::If
                | Token::Case
                | Token::Let
                | Token::Forall
                | Token::Exists
                | Token::Choose
                | Token::Lambda => range.end,
                _ => self.operand_end(at, range.end)?,
            };
            elements.push(Element::Operand(Range::new(at, end)));
            at = end;
            operand_expected = false;
        }
        Ok(elements)
    }

    /// The expression of `elements` from `position` on whose operators bind at
    /// least as tightly as `min`, by TLA+'s precedence.
    fn climb(&self, elements: &[Element], position: &mut usize, min: u8) -> Result<Tree> {
        let mut left = match elements.get(*position) {
            Some(Element::Operand(range)) => {
                *position += 1;
                Tree::Operand(*range)
            }
            Some(Element::Prefix(at)) => {
                *position += 1;
                let operator =
                    precedence::operator(self.token(*at), Fixity::Prefix).ok_or_else(failed)?;
                let operand = self.climb(elements, position, operator.binding() + 1)?;
                Tree::Prefix(*at, Box::new(operand))
            }
            _ => return Err(failed()),
        };
        while let Some(Element::Infix(at)) = elements.get(*position) {
            let operator =
                precedence::operator(self.token(*at), Fixity::Infix).ok_or_else(failed)?;
            if operator.binding() < min {
                break;
            }
            *position += 1;
            let right = self.climb(elements, position, operator.binding() + 1)?;
            left = match left {
                Tree::Infix(product, mut factors)
                    if *self.token(*at) == Token::Times && *self.token(product) == Token::Times =>
                {
                    factors.push(right);
                    Tree::Infix(product, factors)
                }
                left => Tree::Infix(*at, vec![left, right]),
            };
        }
        Ok(left)
    }

    /// Where the junction list whose first bullet is at `bullet` ends: at the
    /// first token outside brackets at or left of the bullet's column that is not
    /// a bullet of the list.
    pub(super) fn list_end(&self, bullet: usize, end: usize) -> usize {
        let column = self.column_at(bullet);
        let kind = self.token(bullet).clone();
        let mut depth = 0usize;
        for at in bullet + 1..end {
            let token = self.token(at);
            if depth == 0
                && self.column_at(at) <= column
                && !(*token == kind && self.column_at(at) == column)
            {
                return at;
            }
            match token {
                Token::LParen | Token::LBrace | Token::LBracket | Token::LAngle => depth += 1,
                Token::RParen | Token::RBrace | Token::RBracket | Token::RAngle => {
                    depth = depth.saturating_sub(1)
                }
                _ => {}
            }
        }
        end
    }

    /// The items of the junction list from `bullet` to `end`.
    fn list_items(&self, bullet: usize, end: usize) -> Vec<Range> {
        let column = self.column_at(bullet);
        let kind = self.token(bullet).clone();
        let bullets: Vec<usize> = self
            .top_level(Range::new(bullet, end))
            .filter(|at| *self.token(*at) == kind && self.column_at(*at) == column)
            .collect();
        bullets
            .iter()
            .zip(bullets.iter().skip(1).copied().chain([end]))
            .map(|(bullet, next)| Range::new(bullet + 1, next))
            .collect()
    }

    /// The positions in `range` outside any bracket opened in it.
    fn top_level(&self, range: Range) -> impl Iterator<Item = usize> + '_ {
        (range.start..range.end)
            .scan(0usize, move |depth, at| {
                let outside = *depth == 0;
                match self.token(at) {
                    Token::LParen | Token::LBrace | Token::LBracket | Token::LAngle => *depth += 1,
                    Token::RParen | Token::RBrace | Token::RBracket | Token::RAngle => {
                        *depth = depth.saturating_sub(1)
                    }
                    _ => {}
                }
                Some((outside, at))
            })
            .filter(|(outside, _)| *outside)
            .map(|(_, at)| at)
    }

    fn first_top_level(&self, range: Range, wanted: &Token) -> Option<usize> {
        self.top_level(range).find(|at| self.token(*at) == wanted)
    }

    /// The parts of `range` between its top-level commas.
    fn comma_separated(&self, range: Range) -> Vec<Range> {
        if range.start >= range.end {
            return Vec::new();
        }
        let commas: Vec<usize> = self
            .top_level(range)
            .filter(|at| *self.token(*at) == Token::Comma)
            .collect();
        std::iter::once(range.start)
            .chain(commas.iter().map(|comma| comma + 1))
            .zip(commas.iter().copied().chain([range.end]))
            .map(|(start, end)| Range::new(start, end))
            .collect()
    }

    /// Where the operand starting at `at` ends: a primary expression and the
    /// primes, function applications and record accesses after it.
    fn operand_end(&self, at: usize, end: usize) -> Result<usize> {
        let mut next = self.primary_end(at, end)?;
        loop {
            next = match self.token(next) {
                _ if next >= end => break,
                Token::Prime | Token::TransitiveClosure | Token::ReflexiveTransitiveClosure => {
                    next + 1
                }
                Token::LBracket => self.closing(next, end)? + 1,
                Token::Dot if matches!(self.token(next + 1), Token::Ident(_)) => next + 2,
                _ => break,
            };
        }
        Ok(next)
    }

    fn primary_end(&self, at: usize, end: usize) -> Result<usize> {
        let after = match self.token(at) {
            Token::Ident(name) if matches!(name.as_ref(), "WF_" | "SF_") => {
                let subscript_end = self.primary_end(at + 1, end)?;
                self.call_end(subscript_end, end)?
            }
            Token::Ident(name) if name.starts_with("WF_") || name.starts_with("SF_") => {
                self.call_end(at + 1, end)?
            }
            _ if self.infix_call_at(at, end) => self.closing(at + 1, end)? + 1,
            Token::Ident(_) => {
                let mut next = self.call_end(at + 1, end)?;
                while *self.token(next) == Token::Bang && next + 1 < end {
                    next = match self.token(next + 1) {
                        Token::Ident(_) => self.call_end(next + 2, end)?,
                        _ if self.infix_call_at(next + 1, end) => self.closing(next + 2, end)? + 1,
                        Token::LParen => self.closing(next + 1, end)? + 1,
                        Token::Int(_)
                        | Token::LAngle
                        | Token::RAngle
                        | Token::Colon
                        | Token::At => next + 2,
                        _ => break,
                    };
                }
                next
            }
            token if crate::lexer::builtin_operator(token).is_some() => {
                self.call_end(at + 1, end)?
            }
            Token::Int(_) | Token::Str(_) | Token::True | Token::False | Token::At => at + 1,
            Token::LParen | Token::LBrace => self.closing(at, end)? + 1,
            Token::LBracket | Token::LAngle => {
                let close = self.closing(at, end)?;
                match self.token(close + 1) {
                    Token::Underscore => self.primary_end(close + 2, end)?,
                    _ => close + 1,
                }
            }
            _ => return Err(failed()),
        };
        match after <= end {
            true => Ok(after),
            false => Err(failed()),
        }
    }

    /// Past the arguments `(...)` at `at`, if there are any.
    fn call_end(&self, at: usize, end: usize) -> Result<usize> {
        match self.token(at) {
            Token::LParen if at < end => Ok(self.closing(at, end)? + 1),
            _ => Ok(at),
        }
    }

    /// The operator at the top of the single operand `range`: the last of its
    /// primes, applications and record accesses, else its primary expression.
    fn operand_expression_node(&self, range: Range) -> Result<Node> {
        let first = self.token(range.start);
        if matches!(first, Token::And | Token::Or) {
            return Ok(Node::tokens(self.list_items(range.start, range.end)));
        }
        if matches!(
            first,
            Token::If | Token::Case | Token::Let | Token::Forall | Token::Exists | Token::Choose
        ) {
            return self.keyword_node(range);
        }
        let primary_end = self.primary_end(range.start, range.end)?;
        let mut postfix = None;
        let mut next = primary_end;
        while next < range.end {
            postfix = Some(next);
            next = match self.token(next) {
                Token::LBracket => self.closing(next, range.end)? + 1,
                Token::Dot => next + 2,
                _ => next + 1,
            };
        }
        let Some(at) = postfix else {
            return self.primary_node(range);
        };
        let applied = Operand::Tokens(Range::new(range.start, at));
        Ok(match self.token(at) {
            Token::LBracket => {
                let close = self.closing(at, range.end)?;
                let mut arguments = self.comma_separated(Range::new(at + 1, close));
                let argument = match arguments.len() {
                    1 => Operand::Tokens(arguments.remove(0)),
                    _ => Operand::Tuple(arguments),
                };
                Node::of(vec![applied, argument])
            }
            Token::Dot => match self.token(at + 1) {
                Token::Ident(field) => Node::of(vec![applied, Operand::Field(field.clone())]),
                _ => return Err(failed()),
            },
            _ => Node::of(vec![applied]),
        })
    }

    fn primary_node(&self, range: Range) -> Result<Node> {
        let inner = |open: usize, close: usize| Range::new(open + 1, close);
        match self.token(range.start) {
            Token::Ident(name) if name.starts_with("WF_") || name.starts_with("SF_") => {
                let (subscript, open) = match name.len() {
                    3 => {
                        let open = self.primary_end(range.start + 1, range.end)?;
                        (Operand::Tokens(Range::new(range.start + 1, open)), open)
                    }
                    _ => (
                        Operand::Name(name[3..].into(), self.tokens[range.start].span),
                        range.start + 1,
                    ),
                };
                let close = self.closing(open, range.end)?;
                Ok(Node::of(vec![
                    subscript,
                    Operand::Tokens(inner(open, close)),
                ]))
            }
            _ if self.infix_call_at(range.start, range.end) => self.call_node(range),
            Token::Ident(name) if *self.token(range.start + 1) == Token::Bang => {
                match self.instance_call_start(name, range) {
                    Some(call) => self.call_node(Range::new(call, range.end)),
                    None => Err(ParseError::new(
                        "selecting from a subexpression name is not supported",
                    )),
                }
            }
            Token::Ident(_) => self.call_node(range),
            token if crate::lexer::builtin_operator(token).is_some() => self.call_node(range),
            Token::Int(_) | Token::Str(_) | Token::True | Token::False | Token::At => Ok(Node {
                literal: true,
                ..Node::default()
            }),
            Token::LBrace => {
                let close = self.closing(range.start, range.end)?;
                self.set_node(inner(range.start, close))
            }
            Token::LBracket => {
                let close = self.closing(range.start, range.end)?;
                match self.token(close + 1) {
                    Token::Underscore => Ok(Node::tokens([
                        inner(range.start, close),
                        Range::new(close + 2, range.end),
                    ])),
                    _ => self.bracket_node(inner(range.start, close)),
                }
            }
            Token::LAngle => {
                let close = self.closing(range.start, range.end)?;
                Ok(match self.token(close + 1) {
                    Token::Underscore => {
                        Node::tokens([inner(range.start, close), Range::new(close + 2, range.end)])
                    }
                    _ => Node::tokens(self.comma_separated(inner(range.start, close))),
                })
            }
            _ => Err(failed()),
        }
    }

    /// Whether an infix operator applied in prefix form to two arguments,
    /// `&(a, b)` for `a & b`, starts at `at`, as the parser reads it.
    fn infix_call_at(&self, at: usize, end: usize) -> bool {
        let junction = matches!(self.token(at), Token::And | Token::Or);
        let infix = precedence::operator(self.token(at), Fixity::Infix);
        if junction || infix.is_none() || *self.token(at + 1) != Token::LParen {
            return false;
        }
        self.closing_bracket(at + 1)
            .is_some_and(|close| close < end && self.top_level_items(at + 2, close) == 2)
    }

    /// Where the operator called through the instance `name` starts in
    /// `name!Op(a, b)` or `name!+(a, b)` (also through instances of the
    /// instance, `name!J!Op`), whose operands are the call's arguments; `None`
    /// when `name` is no instance of the module.
    fn instance_call_start(&self, name: &Arc<str>, range: Range) -> Option<usize> {
        let instance = self
            .instances
            .iter()
            .any(|inst| inst.alias.as_ref() == Some(name) && inst.params.is_empty());
        if !instance {
            return None;
        }
        let mut operator = range.start + 2;
        loop {
            if self.infix_call_at(operator, range.end) {
                return Some(operator);
            }
            let Token::Ident(_) = self.token(operator) else {
                return None;
            };
            let after = self.call_end(operator + 1, range.end).ok()?;
            match *self.token(after) == Token::Bang && after < range.end {
                true => operator = after + 1,
                false => return Some(operator),
            }
        }
    }

    /// `Op` or `Op(a, b)`: an application of `Op` to its arguments.
    fn call_node(&self, range: Range) -> Result<Node> {
        match self.token(range.start + 1) {
            Token::LParen => {
                let close = self.closing(range.start + 1, range.end)?;
                Ok(Node::tokens(
                    self.comma_separated(Range::new(range.start + 2, close)),
                ))
            }
            _ => Ok(Node::default()),
        }
    }

    /// `{a, b}`, `{x \in S : P}` or `{e : x \in S}`, from inside its braces.
    fn set_node(&self, inner: Range) -> Result<Node> {
        let Some(colon) = self.first_top_level(inner, &Token::Colon) else {
            return Ok(Node::tokens(self.comma_separated(inner)));
        };
        let before = Range::new(inner.start, colon);
        let after = Range::new(colon + 1, inner.end);
        match self.bound_groups(before) {
            Some((names, domains)) if domains.len() == 1 && self.binder_count(before) == 1 => {
                Ok(Node {
                    bound: Some(Bound { names, body: after }),
                    ..Node::tokens(domains)
                })
            }
            _ => {
                let (names, domains) = self.bound_groups(after).ok_or_else(failed)?;
                Ok(Node {
                    bound: Some(Bound {
                        names,
                        body: before,
                    }),
                    ..Node::tokens(domains)
                })
            }
        }
    }

    fn binder_count(&self, range: Range) -> usize {
        self.comma_separated(range).len()
    }

    /// The names and the domains of binders `x \in S, y, z \in T, <<p, q>> \in U`;
    /// `None` when `range` holds no binders.
    fn bound_groups(&self, range: Range) -> Option<(Vec<Arc<str>>, Vec<Range>)> {
        let mut names = Vec::new();
        let mut domains = Vec::new();
        for group in self.comma_separated(range) {
            let (declared, domain) = match self.first_top_level(group, &Token::In) {
                Some(at) => (
                    Range::new(group.start, at),
                    Some(Range::new(at + 1, group.end)),
                ),
                None => (group, None),
            };
            match (declared.end - declared.start, self.token(declared.start)) {
                (1, Token::Ident(name)) => names.push(name.clone()),
                (_, Token::LAngle)
                    if self.closing_bracket(declared.start) == Some(declared.end - 1) =>
                {
                    for part in
                        self.comma_separated(Range::new(declared.start + 1, declared.end - 1))
                    {
                        match (part.end - part.start, self.token(part.start)) {
                            (1, Token::Ident(name)) => names.push(name.clone()),
                            _ => return None,
                        }
                    }
                }
                _ => return None,
            }
            domains.extend(domain);
        }
        Some((names, domains))
    }

    /// `[A]_v`'s action aside, the constructs in brackets, from inside them:
    /// `[f EXCEPT ...]`, `[x \in S |-> e]`, `[a |-> e]`, `[S -> T]`, `[a : S]`.
    fn bracket_node(&self, inner: Range) -> Result<Node> {
        if let Some(except) = self.first_top_level(inner, &Token::Except) {
            return Ok(Node {
                except: true,
                ..Node::tokens([Range::new(inner.start, except)])
            });
        }
        if let Some(maps_to) = self.first_top_level(inner, &Token::MapsTo) {
            let binders = Range::new(inner.start, maps_to);
            if self.first_top_level(binders, &Token::In).is_some() {
                let (names, domains) = self.bound_groups(binders).ok_or_else(failed)?;
                return Ok(Node {
                    bound: Some(Bound {
                        names,
                        body: Range::new(maps_to + 1, inner.end),
                    }),
                    ..Node::tokens(domains)
                });
            }
            return self.field_values(inner, &Token::MapsTo);
        }
        if let Some(arrow) = self.first_top_level(inner, &Token::RightArrow) {
            return Ok(Node::tokens([
                Range::new(inner.start, arrow),
                Range::new(arrow + 1, inner.end),
            ]));
        }
        self.field_values(inner, &Token::Colon)
    }

    /// The values of the fields `a |-> e` or `a : S` of `inner`.
    fn field_values(&self, inner: Range, separator: &Token) -> Result<Node> {
        self.comma_separated(inner)
            .into_iter()
            .map(|field| {
                self.first_top_level(field, separator)
                    .map(|at| Range::new(at + 1, field.end))
                    .ok_or_else(failed)
            })
            .collect::<Result<Vec<_>>>()
            .map(Node::tokens)
    }

    fn keyword_node(&self, range: Range) -> Result<Node> {
        match self.token(range.start) {
            Token::If => self.if_node(range),
            Token::Case => self.case_node(range),
            Token::Let => self.let_node(range),
            _ => {
                let binders_start = range.start + 1;
                let colon = self
                    .first_top_level(Range::new(binders_start, range.end), &Token::Colon)
                    .ok_or_else(failed)?;
                let body = Range::new(colon + 1, range.end);
                let (names, domains) = self
                    .bound_groups(Range::new(binders_start, colon))
                    .unwrap_or_default();
                Ok(Node {
                    bound: (!names.is_empty()).then_some(Bound { names, body }),
                    ..Node::tokens(domains)
                })
            }
        }
    }

    fn if_node(&self, range: Range) -> Result<Node> {
        let mut nested = 0usize;
        let mut then = None;
        for at in self.top_level(Range::new(range.start + 1, range.end)) {
            match self.token(at) {
                Token::If => nested += 1,
                Token::Then if nested == 0 && then.is_none() => then = Some(at),
                Token::Else if nested == 0 => {
                    let then = then.ok_or_else(failed)?;
                    return Ok(Node::tokens([
                        Range::new(range.start + 1, then),
                        Range::new(then + 1, at),
                        Range::new(at + 1, range.end),
                    ]));
                }
                Token::Else => nested -= 1,
                _ => {}
            }
        }
        Err(failed())
    }

    /// The arms of the `CASE` in `range`; the arms after an arm whose value is
    /// another `CASE` written without parentheses are that `CASE`'s, as SANY
    /// reads them.
    fn case_node(&self, range: Range) -> Result<Node> {
        let separators: Vec<usize> = self
            .top_level(Range::new(range.start + 1, range.end))
            .take_while(|at| *self.token(*at) != Token::Case)
            .filter(|at| *self.token(*at) == Token::Always)
            .collect();
        let arms = std::iter::once(range.start + 1)
            .chain(separators.iter().map(|at| at + 1))
            .zip(separators.iter().copied().chain([range.end]));
        arms.map(|(start, end)| {
            let arm = Range::new(start, end);
            let arrow = self
                .top_level(arm)
                .find(|at| matches!(self.token(*at), Token::RightArrow | Token::MapsTo))
                .ok_or_else(failed)?;
            let value = Range::new(arrow + 1, end);
            Ok(match self.token(start) {
                Token::Other => Operand::Arm(None, value),
                _ => Operand::Arm(Some(Range::new(start, arrow)), value),
            })
        })
        .collect::<Result<Vec<_>>>()
        .map(Node::of)
    }

    fn let_node(&self, range: Range) -> Result<Node> {
        let mut nested = 0usize;
        for at in self.top_level(Range::new(range.start + 1, range.end)) {
            match self.token(at) {
                Token::Let => nested += 1,
                Token::Def if nested == 0 => {
                    return Ok(Node {
                        definitions: Some(Range::new(range.start, at + 1)),
                        ..Node::tokens([Range::new(at + 1, range.end)])
                    });
                }
                Token::Def => nested -= 1,
                _ => {}
            }
        }
        Err(failed())
    }

    /// The expression labeled `name` in `range`, outside other labels, with the
    /// `LET` definitions around it pushed to `definitions` on the way.
    fn find_label(
        &self,
        range: Range,
        name: &Arc<str>,
        definitions: &mut Vec<Range>,
    ) -> Option<FoundLabel> {
        let range = self.without_parens(range);
        if let Some(label) = self.label_at(range.start) {
            return (label.name == *name).then(|| FoundLabel {
                body: Range::new(label.body_start, range.end),
                params: label.params,
                definitions: definitions.clone(),
            });
        }
        let node = self.node(range).ok()?;
        let pushed = node.definitions.is_some();
        definitions.extend(node.definitions);
        let parts = node
            .operands
            .iter()
            .flat_map(|operand| match operand {
                Operand::Tokens(range) => vec![*range],
                Operand::Tuple(ranges) => ranges.clone(),
                Operand::Arm(guard, value) => guard.iter().copied().chain([*value]).collect(),
                Operand::Field(_) | Operand::Name(..) => Vec::new(),
            })
            .chain(node.bound.map(|bound| bound.body));
        let mut found = None;
        for part in parts {
            found = self.find_label(part, name, definitions);
            if found.is_some() {
                break;
            }
        }
        if pushed {
            definitions.pop();
        }
        found
    }
}
