use std::sync::Arc;

use crate::ast::{Expr, IntDomain, Quantifier, Value};
use crate::eval::{STACK_GROWTH, STACK_RED_ZONE};
use crate::lexer::Token;
use crate::standard_operators::standard_application;

use super::error::{ParseError, Result};
use super::lexing::Parser;
use super::precedence::{self, Fixity, OperatorSegment, OperatorUse};

/// How an infix operator that binds tighter than the relations combines its
/// operands.
enum TermOperator {
    User(Arc<str>),
    Cartesian,
    Builtin(fn(Box<Expr>, Box<Expr>) -> Expr),
}

enum RelationOperator {
    User(Arc<str>),
    Builtin(fn(Box<Expr>, Box<Expr>) -> Expr),
}

impl TermOperator {
    fn builtin(token: &Token) -> Option<Self> {
        Some(Self::Builtin(match token {
            Token::AtAt => Expr::FnMerge,
            Token::ColonGt => Expr::SingleFn,
            Token::SetMinus => Expr::SetMinus,
            Token::Intersect => Expr::Intersect,
            Token::Union => Expr::Union,
            Token::DotDot => Expr::SetRange,
            Token::Plus => Expr::Add,
            Token::Minus => Expr::Sub,
            Token::Concat => Expr::Concat,
            Token::BagAdd => Expr::BagAdd,
            Token::BagSub => Expr::BagSub,
            Token::Star => Expr::Mul,
            Token::Slash | Token::Div => Expr::Div,
            Token::Mod => Expr::Mod,
            Token::Ampersand => Expr::BitwiseAnd,
            Token::Caret => Expr::Exp,
            Token::Times => return Some(Self::Cartesian),
            _ => return None,
        }))
    }
}

impl Parser {
    pub fn parse_expr(&mut self) -> Result<Expr> {
        self.in_own_segment(Self::parse_implication)
    }

    fn in_own_segment(&mut self, parse: fn(&mut Self) -> Result<Expr>) -> Result<Expr> {
        self.operator_segments.push(OperatorSegment::default());
        let parsed = self.on_grown_stack(parse);
        self.operator_segments.pop();
        parsed
    }

    fn on_grown_stack(&mut self, parse: impl FnOnce(&mut Self) -> Result<Expr>) -> Result<Expr> {
        stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || parse(self))
    }

    /// The operand of a prefix operator, which may be another prefix operator, and
    /// so on: the one recursion of the grammar that does not pass a whole
    /// expression, so it grows the stack itself.
    pub(super) fn parse_prefix_operand(&mut self) -> Result<Expr> {
        self.on_grown_stack(Self::parse_unary)
    }

    pub(super) fn parse_bound_domain(&mut self) -> Result<Expr> {
        self.in_own_segment(Self::parse_term)
    }

    fn advance_operator(&mut self, fixity: Fixity) -> Result<Token> {
        if let Some(operator) = precedence::operator(self.peek(), fixity) {
            let span = self.current_span();
            let conflict = self
                .operator_segments
                .last_mut()
                .and_then(|segment| segment.take(OperatorUse { operator, span }));
            if let Some(left) = conflict {
                return Err(ParseError::new(format!(
                    "precedence conflict between `{}` and `{}`: parenthesize",
                    left.operator.symbol, operator.symbol
                ))
                .with_span(left.span.merge(span)));
            }
        }
        Ok(self.advance())
    }

    /// The token that may continue the expression parsed so far as an operator:
    /// the current one, or none (`Eof`) when it sits at or left of the innermost
    /// junction list's bullet. There it ends the list's item, so it applies to the
    /// whole list, inside brackets as outside them, as in SANY.
    fn peek_operator(&self) -> &Token {
        match self.at_enclosing_bullet() {
            true => &Token::Eof,
            false => self.peek(),
        }
    }

    /// An implication, as TLA+ ranks its operators: `=>` binds looser than `<=>`
    /// and `~>`, which bind looser than `/\` and `\/`.
    fn parse_implication(&mut self) -> Result<Expr> {
        let mut left = self.parse_equivalence()?;
        while *self.peek_operator() == Token::Implies {
            self.advance_operator(Fixity::Infix)?;
            let right = self.parse_equivalence()?;
            left = Expr::Implies(Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_equivalence(&mut self) -> Result<Expr> {
        let mut left = self.parse_infix_junction()?;
        loop {
            let combine: fn(Box<Expr>, Box<Expr>) -> Expr = match self.peek_operator() {
                Token::Equiv => Expr::Equiv,
                Token::LeadsTo => Expr::LeadsTo,
                _ => return Ok(left),
            };
            self.advance_operator(Fixity::Infix)?;
            let right = self.parse_infix_junction()?;
            left = combine(Box::new(left), Box::new(right));
        }
    }

    /// Operands joined by infix `/\` or `\/`, which SANY ranks equal: mixing the
    /// two without parentheses is a precedence conflict. A `/\` or `\/` where an
    /// operand starts is the first bullet of a junction list instead. `\land` and
    /// `\lor` are always infix.
    fn parse_infix_junction(&mut self) -> Result<Expr> {
        let mut left = self.parse_composition()?;
        loop {
            let combine: fn(Box<Expr>, Box<Expr>) -> Expr = match self.peek_operator() {
                Token::And | Token::Land => Expr::And,
                Token::Or | Token::Lor => Expr::Or,
                _ => return Ok(left),
            };
            self.advance_operator(Fixity::Infix)?;
            let right = self.parse_composition()?;
            left = combine(Box::new(left), Box::new(right));
        }
    }

    fn parse_composition(&mut self) -> Result<Expr> {
        let mut left = self.parse_comparison()?;
        while *self.peek_operator() == Token::ActionCompose {
            self.advance_operator(Fixity::Infix)?;
            let right = self.parse_comparison()?;
            left = Expr::ActionCompose(Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    pub(super) fn consume_label(&mut self) -> Option<Arc<str>> {
        let Token::Ident(name) = self.peek().clone() else {
            return None;
        };
        let separator = self.label_separator_offset()?;
        self.pos += separator + 1;
        Some(name)
    }

    fn label_separator_offset(&self) -> Option<usize> {
        match self.peek_n(1) {
            Token::LabelSep => Some(1),
            Token::LParen => {
                let mut offset = 2;
                loop {
                    if !matches!(self.peek_n(offset), Token::Ident(_)) {
                        return None;
                    }
                    match self.peek_n(offset + 1) {
                        Token::Comma => offset += 2,
                        Token::RParen => break,
                        _ => return None,
                    }
                }
                (*self.peek_n(offset + 2) == Token::LabelSep).then_some(offset + 2)
            }
            _ => None,
        }
    }

    /// The junction list whose first bullet is the current token: every item is a
    /// whole expression after a bullet of the same kind at the same column.
    pub(super) fn parse_junction_list(
        &mut self,
        combine: fn(Box<Expr>, Box<Expr>) -> Expr,
    ) -> Result<Expr> {
        let kind = self.peek().clone();
        let column = self.current_column();
        self.advance();
        let mut list = self.parse_bullet_item(column)?;
        let mut items = 1;
        while *self.peek() == kind && self.current_column() == column {
            self.advance();
            let item = self.parse_bullet_item(column)?;
            list = combine(Box::new(list), Box::new(item));
            items += 1;
        }
        if items == 1 && can_be_no_formula(&list) {
            return Ok(checked_below_labels(list));
        }
        Ok(list)
    }

    /// One item of a junction list whose bullet is at `column`: an expression that
    /// ends before the first operator at or left of `column`. As in SANY, every
    /// token of the item is right of `column`, also the `)`, `,` or `THEN` of a
    /// construct the item opens; those that end a construct around the list are
    /// not part of the item and may be anywhere. The `!` of a qualified name is not
    /// an operator, so it belongs to the item it follows and cannot apply to the
    /// list.
    fn parse_bullet_item(&mut self, column: u32) -> Result<Expr> {
        if self.at_end_of_bullet_item(column) {
            return Err(
                ParseError::new("the junction list item of this bullet is empty")
                    .with_span(self.previous_span()),
            );
        }
        let start = self.pos;
        self.list_col_stack.push(column);
        let item = self.parse_expr();
        let ends_at_bullet = self.at_enclosing_bullet();
        self.list_col_stack.pop();
        let item = item?;
        let misplaced = self.tokens[start..self.pos]
            .iter()
            .find(|token| self.column_of(token.span.start) <= column)
            .or_else(|| {
                self.tokens
                    .get(self.pos)
                    .filter(|token| ends_at_bullet && token.value == Token::Bang)
            });
        match misplaced {
            Some(token) => Err(ParseError::new(format!(
                "{} is not indented past the bullet of the junction list item it belongs to",
                token.value
            ))
            .with_span(token.span)),
            None if ends_at_bullet => Ok(item),
            None => self.reject_unread_operator().map(|()| item),
        }
    }

    /// Whether nothing of an item follows the bullet at `column`: the next token is
    /// at or left of the bullet, ends a construct around the list, or starts the
    /// next definition.
    fn at_end_of_bullet_item(&self, column: u32) -> bool {
        self.current_column() <= column
            || matches!(
                self.peek(),
                Token::Eof
                    | Token::RParen
                    | Token::RBracket
                    | Token::RBrace
                    | Token::RAngle
                    | Token::Comma
                    | Token::Then
                    | Token::Else
                    | Token::Def
            )
            || (matches!(self.peek(), Token::Ident(_)) && self.at_unit_start())
    }

    /// An operator right of the bullet belongs to the item. An item that stopped
    /// before one, as before an infix `$` that no module defines, is an error here:
    /// left to the parser around the list, the operator would apply to the whole
    /// list.
    fn reject_unread_operator(&self) -> Result<()> {
        let token = self.peek();
        let case_separator = *token == Token::LBracket && *self.peek_n(1) == Token::RBracket;
        let selects = matches!(token, Token::LBracket | Token::Dot | Token::Bang);
        let applies = selects
            || precedence::operator(token, Fixity::Infix).is_some()
            || precedence::operator(token, Fixity::Postfix).is_some();
        match applies && !case_separator {
            true => Err(ParseError::new(format!("unexpected {token}"))
                .with_span(self.current_span())
                .with_context("the end of the junction list item", format!("{token}"))),
            false => Ok(()),
        }
    }

    /// Whether the current token sits at or left of the bullet column of the
    /// innermost junction list being parsed.
    pub(super) fn at_enclosing_bullet(&self) -> bool {
        self.list_col_stack
            .last()
            .is_some_and(|&bullet| self.current_column() <= bullet)
    }

    fn unbounded_binders_at(&self, offset: usize) -> bool {
        let mut at = offset;
        while matches!(self.peek_n(at), Token::Ident(_)) {
            match self.peek_n(at + 1) {
                Token::Colon => return true,
                Token::Comma => at += 2,
                _ => return false,
            }
        }
        false
    }

    fn parse_unbounded_quantifier(&mut self, quantifier: Quantifier) -> Result<Expr> {
        let mut names = vec![self.expect_ident()?];
        while *self.peek() == Token::Comma {
            self.advance();
            let span = self.current_span();
            let name = self.expect_ident()?;
            if names.contains(&name) {
                return Err(
                    ParseError::new(format!("multiply-defined symbol '{name}'")).with_span(span)
                );
            }
            names.push(name);
        }
        self.expect(Token::Colon)?;
        let declared = self.instances.len();
        let body = self.parse_expr()?;
        self.bind_around(declared..self.instances.len(), &names);
        Ok(names.into_iter().rev().fold(body, |body, name| {
            let domain = Box::new(Expr::Unbounded(quantifier, name.clone()));
            match quantifier {
                Quantifier::Forall | Quantifier::TemporalForall => {
                    Expr::Forall(name, domain, Box::new(body))
                }
                Quantifier::Exists | Quantifier::TemporalExists => {
                    Expr::Exists(name, domain, Box::new(body))
                }
            }
        }))
    }

    /// Two terms joined by a relation. The relations share one precedence and do
    /// not associate, so a second one after the first is a precedence conflict,
    /// which `advance_operator` reports.
    fn parse_comparison(&mut self) -> Result<Expr> {
        let mut left = self.parse_term()?;
        while let Some(relation) = self.peek_relation() {
            self.advance_operator(Fixity::Infix)?;
            let right = Box::new(self.parse_term()?);
            left = match relation {
                RelationOperator::User(name) => Expr::CustomOp(name, Box::new(left), right),
                RelationOperator::Builtin(combine) => combine(Box::new(left), right),
            };
        }
        Ok(left)
    }

    fn peek_relation(&self) -> Option<RelationOperator> {
        if let Some((name, operator)) = self.peek_user_infix() {
            return operator
                .is_relation()
                .then_some(RelationOperator::User(name));
        }
        Some(RelationOperator::Builtin(match self.peek_operator() {
            Token::Eq => Expr::Eq,
            Token::Neq => Expr::Neq,
            Token::Lt => Expr::Lt,
            Token::Le => Expr::Le,
            Token::Gt => Expr::Gt,
            Token::Ge => Expr::Ge,
            Token::In => Expr::In,
            Token::NotIn => Expr::NotIn,
            Token::Subseteq => Expr::Subset,
            Token::SqSubseteq => Expr::SqSubseteq,
            _ => return None,
        }))
    }

    /// The user-definable infix operator at the current token, with its SANY
    /// precedence: a symbol only TLA+ users define (`++`, `\prec`), or a
    /// built-in one (`\o`, `:>`, `/`...) that a definition, an operator
    /// parameter or a constant of the module redefines.
    fn peek_user_infix(&self) -> Option<(Arc<str>, precedence::Operator)> {
        let token = self.peek_operator();
        let name = match token {
            Token::CustomOp(name) => name.clone(),
            token => Self::infix_op_name(token).filter(|name| {
                self.user_infix_ops.contains(name) || self.infix_params.contains(name)
            })?,
        };
        Some((name, precedence::operator(token, Fixity::Infix)?))
    }

    fn peek_term_operator(&self) -> Option<(precedence::Operator, TermOperator)> {
        if let Some((name, operator)) = self.peek_user_infix() {
            return operator
                .joins_terms()
                .then_some((operator, TermOperator::User(name)));
        }
        let token = self.peek_operator();
        let combine = TermOperator::builtin(token)?;
        let operator = precedence::operator(token, Fixity::Infix)?;
        Some((operator, combine))
    }

    /// A term: the operands of a relation, joined by the infix operators that
    /// bind tighter than the relations (`@@` through `^`). The operators nest by
    /// their SANY precedence ranges, so `1..2 \cup 4..5` is `(1..2) \cup (4..5)`
    /// and `7 % 2 * 3` is `7 % (2 * 3)`; combinations SANY rejects as
    /// precedence conflicts are reported by the operator segment.
    fn parse_term(&mut self) -> Result<Expr> {
        self.parse_term_within(None)
    }

    /// The operand of `enclosing`, or a whole term without one: it takes the
    /// infix operators that bind tighter than `enclosing` and leaves the rest
    /// to the caller.
    fn parse_term_within(&mut self, enclosing: Option<precedence::Operator>) -> Result<Expr> {
        let mut left = self.parse_term_operand()?;
        let mut in_product = false;
        while let Some((operator, combine)) = self.peek_term_operator() {
            if enclosing.is_some_and(|outer| !outer.shifts_before(operator)) {
                break;
            }
            if *self.peek() == Token::Slash
                && matches!(combine, TermOperator::Builtin(_))
                && self.integer_slash.is_none()
            {
                let span = self.current_span();
                self.integer_slash = Some(span);
                self.warnings.push(crate::span::Spanned::new(
                    super::SLASH_DIVISION_WARNING.to_string(),
                    span,
                ));
            }
            self.advance_operator(Fixity::Infix)?;
            let right = self.parse_term_within(Some(operator))?;
            let continues_product = matches!(combine, TermOperator::Cartesian);
            left = match combine {
                TermOperator::User(name) => Expr::CustomOp(name, Box::new(left), Box::new(right)),
                TermOperator::Builtin(combine) => combine(Box::new(left), Box::new(right)),
                TermOperator::Cartesian => match left {
                    Expr::Cartesian(mut sets) if in_product => {
                        sets.push(right);
                        Expr::Cartesian(sets)
                    }
                    other => Expr::Cartesian(vec![other, right]),
                },
            };
            in_product = continues_product;
        }
        Ok(left)
    }

    /// An operand of a term: a prefix `-`, `SUBSET`, `UNION` or `DOMAIN` takes
    /// the infix operators that bind tighter than it (`-a * b` is `-(a * b)`,
    /// `SUBSET a ^ b` is `SUBSET (a ^ b)`).
    fn parse_term_operand(&mut self) -> Result<Expr> {
        let apply: fn(Box<Expr>) -> Expr = match self.peek() {
            Token::Minus if !self.at_infix_operator_call() => Expr::Neg,
            Token::Subset => Expr::Powerset,
            Token::BigUnion => Expr::BigUnion,
            Token::Domain => Expr::Domain,
            _ => return self.parse_unary(),
        };
        let Some(operator) = precedence::operator(self.peek(), Fixity::Prefix) else {
            return self.parse_unary();
        };
        self.advance_operator(Fixity::Prefix)?;
        let operand = self.on_grown_stack(|parser| parser.parse_term_within(Some(operator)))?;
        Ok(apply(Box::new(operand)))
    }

    pub(super) fn parse_unary(&mut self) -> Result<Expr> {
        if let Some((name, arity)) = crate::lexer::builtin_operator(self.peek())
            && self.overrides_here(name)
        {
            self.advance();
            let mut args = Vec::with_capacity(arity);
            if arity > 0 {
                self.expect(Token::LParen)?;
                args.push(self.parse_argument()?);
                while *self.peek() == Token::Comma {
                    self.advance();
                    args.push(self.parse_argument()?);
                }
                self.expect(Token::RParen)?;
            }
            let call = if args.is_empty() {
                Expr::Var(name.into())
            } else {
                Expr::FnCall(name.into(), args)
            };
            return self.parse_postfix_ops(call);
        }
        match self.peek() {
            Token::Not => {
                self.advance_operator(Fixity::Prefix)?;
                let expr = self.on_grown_stack(Self::parse_composition)?;
                Ok(Expr::Not(Box::new(expr)))
            }
            Token::Minus if !self.at_infix_operator_call() => self.parse_term_operand(),
            Token::Domain | Token::Subset | Token::BigUnion => self.parse_term_operand(),
            Token::Cardinality => {
                self.advance();
                self.expect(Token::LParen)?;
                let expr = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::Cardinality(Box::new(expr)))
            }
            Token::IsFiniteSet => {
                self.advance();
                self.expect(Token::LParen)?;
                let expr = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::IsFiniteSet(Box::new(expr)))
            }
            Token::Len => {
                self.advance();
                self.expect(Token::LParen)?;
                let expr = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::Len(Box::new(expr)))
            }
            Token::Head => {
                self.advance();
                self.expect(Token::LParen)?;
                let expr = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::Head(Box::new(expr)))
            }
            Token::Tail => {
                self.advance();
                self.expect(Token::LParen)?;
                let expr = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::Tail(Box::new(expr)))
            }
            Token::Append => {
                self.advance();
                self.expect(Token::LParen)?;
                let seq = self.parse_expr()?;
                self.expect(Token::Comma)?;
                let elem = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::Append(Box::new(seq), Box::new(elem)))
            }
            Token::SubSeq => {
                self.advance();
                self.expect(Token::LParen)?;
                let seq = self.parse_expr()?;
                self.expect(Token::Comma)?;
                let start = self.parse_expr()?;
                self.expect(Token::Comma)?;
                let end = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::SubSeq(Box::new(seq), Box::new(start), Box::new(end)))
            }
            Token::SelectSeq => {
                self.advance();
                self.expect(Token::LParen)?;
                let seq = self.parse_expr()?;
                self.expect(Token::Comma)?;
                let test = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::SelectSeq(Box::new(seq), Box::new(test)))
            }
            Token::Seq => {
                self.advance();
                self.expect(Token::LParen)?;
                let domain = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::SeqSet(Box::new(domain)))
            }
            Token::Print => {
                self.advance();
                self.expect(Token::LParen)?;
                let val = self.parse_expr()?;
                self.expect(Token::Comma)?;
                let expr = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::Print(Box::new(val), Box::new(expr)))
            }
            Token::Assert => {
                self.advance();
                self.expect(Token::LParen)?;
                let cond = self.parse_expr()?;
                self.expect(Token::Comma)?;
                let msg = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::Assert(Box::new(cond), Box::new(msg)))
            }
            Token::JavaTime => {
                self.advance();
                self.parse_postfix_ops(Expr::JavaTime)
            }
            Token::SystemTime => {
                self.advance();
                self.parse_postfix_ops(Expr::SystemTime)
            }
            Token::Permutations => {
                self.advance();
                self.expect(Token::LParen)?;
                let set = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::Permutations(Box::new(set)))
            }
            Token::SortSeq => {
                self.advance();
                self.expect(Token::LParen)?;
                let seq = self.parse_expr()?;
                self.expect(Token::Comma)?;
                let cmp = self.parse_argument()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::SortSeq(Box::new(seq), Box::new(cmp)))
            }
            Token::PrintT => {
                self.advance();
                self.expect(Token::LParen)?;
                let val = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::PrintT(Box::new(val)))
            }
            Token::TLCToString => {
                self.advance();
                self.expect(Token::LParen)?;
                let val = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::TLCToString(Box::new(val)))
            }
            Token::RandomElement => {
                self.advance();
                self.expect(Token::LParen)?;
                let set = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::RandomElement(Box::new(set)))
            }
            Token::TLCGet => {
                self.advance();
                self.expect(Token::LParen)?;
                let idx = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::TLCGet(Box::new(idx)))
            }
            Token::TLCSet => {
                self.advance();
                self.expect(Token::LParen)?;
                let idx = self.parse_expr()?;
                self.expect(Token::Comma)?;
                let val = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::TLCSet(Box::new(idx), Box::new(val)))
            }
            Token::Any => {
                self.advance();
                self.parse_postfix_ops(Expr::Any)
            }
            Token::TLCEval => {
                self.advance();
                self.expect(Token::LParen)?;
                let val = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::TLCEval(Box::new(val)))
            }
            Token::IsABag => {
                self.advance();
                self.expect(Token::LParen)?;
                let bag = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::IsABag(Box::new(bag)))
            }
            Token::BagToSet => {
                self.advance();
                self.expect(Token::LParen)?;
                let bag = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::BagToSet(Box::new(bag)))
            }
            Token::SetToBag => {
                self.advance();
                self.expect(Token::LParen)?;
                let set = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::SetToBag(Box::new(set)))
            }
            Token::BagIn => {
                self.advance();
                self.expect(Token::LParen)?;
                let elem = self.parse_expr()?;
                self.expect(Token::Comma)?;
                let bag = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::BagIn(Box::new(elem), Box::new(bag)))
            }
            Token::EmptyBag => {
                self.advance();
                self.parse_postfix_ops(Expr::EmptyBag)
            }
            Token::Nat => {
                self.advance();
                self.parse_postfix_ops(Expr::Lit(Value::IntSet(IntDomain::Nat)))
            }
            Token::Integers => {
                self.advance();
                self.parse_postfix_ops(Expr::Lit(Value::IntSet(IntDomain::Int)))
            }
            Token::BagUnion => {
                self.advance();
                self.expect(Token::LParen)?;
                let bags = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::BagUnion(Box::new(bags)))
            }
            Token::SubBag => {
                self.advance();
                self.expect(Token::LParen)?;
                let bag = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::SubBag(Box::new(bag)))
            }
            Token::BagOfAll => {
                self.advance();
                self.expect(Token::LParen)?;
                let expr = self.parse_expr()?;
                self.expect(Token::Comma)?;
                let bag = self.parse_expr()?;
                self.expect(Token::RParen)?;
                let operator =
                    crate::substitution::applied_to(&expr, &[crate::substitution::ELEMENT]);
                self.parse_postfix_ops(Expr::BagOfAll(Box::new(operator), Box::new(bag)))
            }
            Token::BagCardinality => {
                self.advance();
                self.expect(Token::LParen)?;
                let bag = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::BagCardinality(Box::new(bag)))
            }
            Token::CopiesIn => {
                self.advance();
                self.expect(Token::LParen)?;
                let elem = self.parse_expr()?;
                self.expect(Token::Comma)?;
                let bag = self.parse_expr()?;
                self.expect(Token::RParen)?;
                self.parse_postfix_ops(Expr::CopiesIn(Box::new(elem), Box::new(bag)))
            }
            Token::Unchanged => {
                self.advance_operator(Fixity::Prefix)?;
                self.parse_unchanged()
            }
            Token::Choose => {
                self.advance();
                self.parse_choose()
            }
            Token::Lambda => {
                self.advance();
                self.parse_lambda()
            }
            Token::Exists if self.unbounded_binders_at(1) => {
                self.advance();
                self.parse_unbounded_quantifier(Quantifier::Exists)
            }
            Token::Forall if self.unbounded_binders_at(1) => {
                self.advance();
                self.parse_unbounded_quantifier(Quantifier::Forall)
            }
            Token::CustomOp(name)
                if matches!(&**name, "\\AA" | "\\EE") && self.unbounded_binders_at(1) =>
            {
                let quantifier = if &**name == "\\AA" {
                    Quantifier::TemporalForall
                } else {
                    Quantifier::TemporalExists
                };
                self.advance();
                self.parse_unbounded_quantifier(quantifier)
            }
            Token::Exists => {
                self.advance();
                self.parse_quantifier(true)
            }
            Token::Forall => {
                self.advance();
                self.parse_quantifier(false)
            }
            Token::If => {
                self.advance();
                self.parse_if()
            }
            Token::Case => {
                self.advance();
                self.parse_case()
            }
            Token::Let => {
                self.advance();
                self.parse_let()
            }
            Token::Eventually => {
                self.advance_operator(Fixity::Prefix)?;
                let inner = self.parse_prefix_operand()?;
                Ok(Expr::Eventually(Box::new(inner)))
            }
            Token::Always => {
                self.advance_operator(Fixity::Prefix)?;
                if *self.peek() == Token::LBracket && !self.at_function_or_record() {
                    self.advance();
                    let action = self.parse_expr()?;
                    self.expect(Token::RBracket)?;
                    self.expect(Token::Underscore)?;
                    let subscript = self.parse_subscript(false)?;
                    return Ok(Expr::BoxAction(Box::new(action), Box::new(subscript)));
                }
                if let Some(box_action) = self.parse_parenthesized_box_action() {
                    return Ok(box_action);
                }
                let inner = self.parse_prefix_operand()?;
                Ok(Expr::Always(Box::new(inner)))
            }
            Token::Enabled => {
                self.advance_operator(Fixity::Prefix)?;
                let action = self.parse_prefix_operand()?;
                Ok(Expr::EnabledOp(Box::new(action)))
            }
            _ => self.parse_postfix(),
        }
    }

    /// Whether the `[` at the current token opens a function, a set of functions, a record or
    /// an `EXCEPT` rather than the action of `[A]_v`. The `->` of a `CASE` opens none.
    fn at_function_or_record(&self) -> bool {
        self.closing_bracket(self.pos).is_some_and(|close| {
            let has = |token| self.has_top_level(token, self.pos + 1, close);
            has(Token::MapsTo) || has(Token::Except) || has(Token::RightArrow) && !has(Token::Case)
        })
    }

    fn parse_parenthesized_box_action(&mut self) -> Option<Expr> {
        let start = self.pos;
        let mut opened = 0;
        while *self.peek() == Token::LParen {
            self.advance();
            opened += 1;
        }
        let parsed = (opened > 0 && *self.peek() == Token::LBracket)
            .then(|| self.parse_box_action_in_parens(opened))
            .and_then(Result::ok);
        if parsed.is_none() {
            self.pos = start;
        }
        parsed
    }

    fn parse_box_action_in_parens(&mut self, opened: u32) -> Result<Expr> {
        self.expect(Token::LBracket)?;
        let action = self.parse_expr()?;
        self.expect(Token::RBracket)?;
        self.expect(Token::Underscore)?;
        let subscript = self.parse_subscript(false)?;
        for _ in 0..opened {
            self.expect(Token::RParen)?;
        }
        Ok(Expr::BoxAction(Box::new(action), Box::new(subscript)))
    }

    fn parse_postfix(&mut self) -> Result<Expr> {
        let expr = self.parse_primary()?;
        self.parse_postfix_ops(expr)
    }

    /// The primes, function applications `[e]` and record accesses `.f` that
    /// follow `expr`, applied left to right.
    fn parse_postfix_ops(&mut self, mut expr: Expr) -> Result<Expr> {
        loop {
            match self.peek_operator() {
                Token::Prime => {
                    self.advance_operator(Fixity::Postfix)?;
                    let constants: Vec<Arc<str>> = self
                        .constants
                        .iter()
                        .chain(
                            self.named_definitions
                                .intersection(&self.constant_definitions),
                        )
                        .cloned()
                        .collect();
                    expr = crate::substitution::prime_distribute(&expr, &constants);
                }
                Token::LBracket => {
                    self.advance();
                    if *self.peek() == Token::Except {
                        self.advance();
                        let updates = self.parse_except_updates()?;
                        self.expect(Token::RBracket)?;
                        expr = Expr::Except(Box::new(expr), updates);
                    } else {
                        let idx = self.parse_arguments()?;
                        self.expect(Token::RBracket)?;
                        if let Expr::Lit(Value::Int(n)) = &idx {
                            if *n > 0 {
                                expr = Expr::TupleAccess(Box::new(expr), (*n - 1) as usize);
                            } else {
                                expr = Expr::FnApp(Box::new(expr), Box::new(idx));
                            }
                        } else {
                            expr = Expr::FnApp(Box::new(expr), Box::new(idx));
                        }
                    }
                }
                Token::Dot => {
                    self.advance();
                    let field = self.expect_ident()?;
                    expr = Expr::RecordAccess(Box::new(expr), field);
                }
                Token::TransitiveClosure => {
                    self.advance_operator(Fixity::Postfix)?;
                    expr = Expr::TransitiveClosure(Box::new(expr));
                }
                Token::ReflexiveTransitiveClosure => {
                    self.advance_operator(Fixity::Postfix)?;
                    expr = Expr::ReflexiveTransitiveClosure(Box::new(expr));
                }
                Token::Bang => {
                    expr = self.parse_qualified_suffix(expr)?;
                }
                _ => break,
            }
        }
        Ok(expr)
    }

    /// The name `I!op` gives an infix operator of the standard modules that a
    /// module cannot define in tla-rs (`+` of Naturals, `\sqsubseteq` of Bags):
    /// the instance resolves it to the standard operator when its module imports
    /// that standard module.
    fn standard_module_infix(token: &Token) -> Option<Arc<str>> {
        let symbol = match token {
            Token::Plus => "+",
            Token::Minus => "-",
            Token::Star => "*",
            Token::Caret => "^",
            Token::Lt => "<",
            Token::Gt => ">",
            Token::Le => "leq",
            Token::Ge => "geq",
            Token::Mod => "%",
            Token::Div => "div",
            Token::DotDot => "..",
            Token::SqSubseteq => "sqsubseteq",
            _ => return None,
        };
        Some(crate::ast::infix_key(symbol))
    }

    pub(super) fn parse_qualified_suffix(&mut self, expr: Expr) -> Result<Expr> {
        if let Expr::QualifiedCall(instance, operator, arguments) = &expr
            && self.at_selector(false)
        {
            return self.select_instance_subexpression(instance, operator, arguments);
        }
        if *self.peek_n(1) == Token::Colon {
            self.check_selected_operator(self.pos)?;
            self.advance();
            self.advance();
            return Ok(expr);
        }
        self.expect(Token::Bang)?;
        let symbol =
            Self::infix_op_name(self.peek()).or_else(|| Self::standard_module_infix(self.peek()));
        let op_name = match symbol {
            Some(symbol) => {
                self.advance();
                symbol
            }
            None => self.expect_ident()?,
        };
        let args = match self.peek() {
            Token::LParen => self.parse_call_arguments()?,
            _ => Vec::new(),
        };
        Ok(self.qualified_call(expr, op_name, args))
    }

    /// The arguments of a call in their parentheses.
    pub(super) fn parse_call_arguments(&mut self) -> Result<Vec<Expr>> {
        let mut args = Vec::new();
        self.expect(Token::LParen)?;
        if *self.peek() != Token::RParen {
            args.push(self.parse_argument()?);
            while *self.peek() == Token::Comma {
                self.advance();
                args.push(self.parse_argument()?);
            }
        }
        self.expect(Token::RParen)?;
        Ok(args)
    }

    /// What `prefix!operator(args)` is when `prefix` names an instance that the module declares of
    /// a standard module: the operator itself, unless the cfg replaces it. One of FiniteSets stays
    /// a call, which does not need that module to be extended.
    fn standard_call(&self, prefix: &Expr, operator: &Arc<str>, args: &[Expr]) -> Option<Expr> {
        let Expr::Var(alias) = prefix else {
            return None;
        };
        let instance = self
            .instances
            .iter()
            .find(|instance| instance.alias.as_ref() == Some(alias))?;
        let is_standard = instance.params.is_empty()
            && crate::stdlib::is_stdlib_module(&instance.module_name)
            && instance.module_name.as_ref() != "FiniteSets"
            && !self.operator_overrides.contains_key(operator);
        is_standard
            .then(|| standard_application(&instance.module_name, operator, args))
            .flatten()
    }

    /// `prefix!operator(args)`, where `prefix` names an instance, or one in an instance.
    pub(super) fn qualified_call(&self, prefix: Expr, operator: Arc<str>, args: Vec<Expr>) -> Expr {
        if let Some(standard) = self.standard_call(&prefix, &operator, &args) {
            return standard;
        }
        let instance = match prefix {
            Expr::QualifiedCall(outer, nested, nested_args) => match *outer {
                Expr::Var(outer) if nested_args.is_empty() => {
                    Expr::Var(format!("{outer}!{nested}").into())
                }
                Expr::Var(outer) => Expr::FnCall(format!("{outer}!{nested}").into(), nested_args),
                Expr::FnCall(outer, outer_args) => Expr::FnCall(
                    format!("{outer}!{nested}").into(),
                    outer_args.into_iter().chain(nested_args).collect(),
                ),
                other => Expr::QualifiedCall(Box::new(other), nested, nested_args),
            },
            other => other,
        };
        Expr::QualifiedCall(Box::new(instance), operator, args)
    }
}

impl Parser {
    /// SANY's checks of the selector `Op!:` whose `!` is the token at `bang`: it
    /// follows a name, applied to as many arguments as that operator takes, and
    /// the name is a definition, not a variable, a constant or a bound name.
    /// An operator of an instance, `I!Op!:`, is checked where it is evaluated.
    fn check_selected_operator(&self, bang: usize) -> Result<()> {
        let token = |index: usize| self.tokens.get(index).map(|token| &token.value);
        let not_a_name = || {
            ParseError::new("`!:` can be used only after the name of an operator")
                .with_span(self.current_span())
        };
        let before = bang.checked_sub(1).ok_or_else(not_a_name)?;
        let (name_at, arguments, span) = match token(before) {
            Some(Token::RParen) => {
                let open = self.opening_bracket(before).ok_or_else(not_a_name)?;
                let name_at = open.checked_sub(1).ok_or_else(not_a_name)?;
                let arguments = self
                    .call_arguments
                    .filter(|(end, _)| *end == bang)
                    .map(|(_, arguments)| arguments);
                let span = self.tokens.get(open).ok_or_else(not_a_name)?.span;
                (name_at, arguments, span)
            }
            Some(Token::Colon) => {
                let span = self.tokens.get(before).ok_or_else(not_a_name)?.span;
                return Err(
                    ParseError::new("`!:` can be used only after the name of an operator")
                        .with_span(span),
                );
            }
            _ => {
                let span = self.tokens.get(before).ok_or_else(not_a_name)?.span;
                (before, Some(0), span)
            }
        };
        let qualified = name_at.checked_sub(1).and_then(token) == Some(&Token::Bang);
        let (name, arity) = match token(name_at) {
            Some(Token::Ident(_)) if qualified => return Ok(()),
            Some(Token::Ident(name)) => (
                name.clone(),
                self.selected_operator_arity(name).map_err(|error| {
                    error.with_span(self.tokens.get(name_at).map_or(span, |token| token.span))
                })?,
            ),
            Some(other) => match crate::lexer::builtin_operator(other) {
                Some((name, arity)) => (Arc::from(name), Some(arity)),
                None => return Err(not_a_name()),
            },
            None => return Err(not_a_name()),
        };
        match (arity, arguments) {
            (Some(arity), Some(arguments)) if arity != arguments => Err(ParseError::new(format!(
                "the operator {name} requires {arity} arguments"
            ))
            .with_span(span)),
            _ => Ok(()),
        }
    }

    /// The argument count of the operator `name` a selector names, `None` when it
    /// is not known here: a `RECURSIVE` operator not defined yet, or a name the
    /// module may take from a module it extends or instantiates without a name.
    fn selected_operator_arity(&self, name: &Arc<str>) -> Result<Option<usize>> {
        if let Some((_, arity)) = self
            .let_arities
            .iter()
            .rev()
            .find(|(let_name, _)| let_name == name)
        {
            return Ok(Some(*arity));
        }
        if let Some((params, _)) = self.fn_definitions.get(name) {
            return Ok(Some(params.len()));
        }
        if self.definitions.contains_key(name) {
            return Ok(Some(0));
        }
        if let Some(arity) = super::builtin_arity(name).filter(|_| self.is_standard_operator(name))
        {
            return Ok(Some(arity));
        }
        let declared = self.variables.contains(name) || self.constants.contains(name);
        let imported = self
            .extends
            .iter()
            .chain(&self.enclosing.extends)
            .any(|module| !crate::stdlib::is_stdlib_module(module))
            || self
                .instances
                .iter()
                .chain(&self.enclosing.instances)
                .any(|instance| instance.alias.is_none());
        if self.recursive_names.contains(name) || (!declared && imported) {
            return Ok(None);
        }
        Err(ParseError::new(format!(
            "cannot take subexpression of `{name}`"
        )))
    }

    /// The bracket that the closing bracket at `close` closes.
    fn opening_bracket(&self, close: usize) -> Option<usize> {
        let mut depth = 0usize;
        for index in (0..=close).rev() {
            match self.tokens.get(index)?.value {
                Token::RParen | Token::RBrace | Token::RBracket | Token::RAngle => depth += 1,
                Token::LParen | Token::LBrace | Token::LBracket | Token::LAngle => {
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
}

pub(super) fn wrap_with_label(expr: Expr, label: Option<Arc<str>>) -> Expr {
    match label {
        Some(name) => Expr::LabeledAction(name, Box::new(expr)),
        None => expr,
    }
}

/// `item` as a formula, below its labels, which name the step.
fn checked_below_labels(item: Expr) -> Expr {
    match item {
        Expr::LabeledAction(label, body) => {
            Expr::LabeledAction(label, Box::new(checked_below_labels(*body)))
        }
        _ => crate::ast::checked_formula(item),
    }
}

/// Whether `item`, the only one of a junction list, can have a value that is neither TRUE
/// nor FALSE: the list is then an error, as one of two items is.
fn can_be_no_formula(item: &Expr) -> bool {
    match item {
        Expr::Lit(value) => !matches!(value, Value::Bool(_)),
        Expr::If(_, first, second) => can_be_no_formula(first) || can_be_no_formula(second),
        Expr::Case(arms) => arms.iter().any(|(_, value)| can_be_no_formula(value)),
        Expr::Let(_, _, body) | Expr::LabeledAction(_, body) => can_be_no_formula(body),
        Expr::And(..)
        | Expr::Or(..)
        | Expr::Not(..)
        | Expr::Implies(..)
        | Expr::Equiv(..)
        | Expr::Eq(..)
        | Expr::Neq(..)
        | Expr::In(..)
        | Expr::NotIn(..)
        | Expr::Lt(..)
        | Expr::Le(..)
        | Expr::Gt(..)
        | Expr::Ge(..)
        | Expr::Subset(..)
        | Expr::SqSubseteq(..)
        | Expr::IsFiniteSet(..)
        | Expr::IsABag(..)
        | Expr::BagIn(..)
        | Expr::Exists(..)
        | Expr::Forall(..)
        | Expr::Unbounded(..)
        | Expr::MatchesTuple(..)
        | Expr::PrintT(..)
        | Expr::Assert(..)
        | Expr::TLCSet(..)
        | Expr::Unchanged(..)
        | Expr::Always(..)
        | Expr::Eventually(..)
        | Expr::LeadsTo(..)
        | Expr::WeakFairness(..)
        | Expr::StrongFairness(..)
        | Expr::BoxAction(..)
        | Expr::DiamondAction(..)
        | Expr::ActionCompose(..)
        | Expr::EnabledOp(..)
        | Expr::InstanceEnabled(..)
        | Expr::Unparsed(_) => false,
        _ => true,
    }
}
