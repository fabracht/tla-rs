use std::sync::Arc;

use crate::ast::{Expr, Quantifier, Value};
use crate::lexer::Token;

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
        self.in_own_segment(Self::parse_implies)
    }

    pub(super) fn in_own_segment(&mut self, parse: fn(&mut Self) -> Result<Expr>) -> Result<Expr> {
        self.operator_segments.push(OperatorSegment::default());
        let parsed = parse(self);
        self.operator_segments.pop();
        parsed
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

    fn parse_implies(&mut self) -> Result<Expr> {
        self.parse_implication(Self::parse_or)
    }

    /// An `IF` condition: an expression in which a `/\` left of a bulleted
    /// condition's bullet, outside an enclosing junction list, continues the
    /// condition as an infix conjunction, and `=>` or `<=>` after it takes the
    /// whole conjunction, as in SANY.
    pub(super) fn parse_if_condition(&mut self) -> Result<Expr> {
        self.in_own_segment(|parser| parser.parse_implication(Self::parse_continued_disjunction))
    }

    fn parse_continued_disjunction(&mut self) -> Result<Expr> {
        let mut left = self.parse_or()?;
        while *self.peek() == Token::And && !self.at_enclosing_bullet() {
            self.advance_operator(Fixity::Infix)?;
            let right = self.parse_and_conjunct(None)?;
            left = Expr::And(Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    /// An implication over `operand`s, as TLA+ ranks them: `=>` binds looser than
    /// `<=>` and `~>`, which bind looser than the junctions `operand` parses. An
    /// operator at or left of the enclosing bullet column ends the expression, so
    /// it applies to the junction list the expression is an item of.
    fn parse_implication(&mut self, operand: fn(&mut Self) -> Result<Expr>) -> Result<Expr> {
        let mut left = self.parse_equivalence(operand)?;
        while *self.peek() == Token::Implies && !self.at_enclosing_bullet() {
            self.advance_operator(Fixity::Infix)?;
            let right = self.parse_equivalence(operand)?;
            left = Expr::Implies(Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_equivalence(&mut self, operand: fn(&mut Self) -> Result<Expr>) -> Result<Expr> {
        let mut left = operand(self)?;
        loop {
            let combine: fn(Box<Expr>, Box<Expr>) -> Expr = match self.peek() {
                Token::Equiv => Expr::Equiv,
                Token::LeadsTo => Expr::LeadsTo,
                _ => break,
            };
            if self.at_enclosing_bullet() {
                break;
            }
            self.advance_operator(Fixity::Infix)?;
            let right = operand(self)?;
            left = combine(Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    pub(super) fn consume_label(&mut self) -> Option<Arc<str>> {
        let Token::Ident(name) = self.peek().clone() else {
            return None;
        };
        let separator = self.label_separator_offset()?;
        self.pos += separator + 1;
        if let Some(segment) = self.operator_segments.last_mut() {
            segment.mark_labeled();
        }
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

    fn parse_or(&mut self) -> Result<Expr> {
        let bullet = if *self.peek() == Token::Or {
            let column = self.current_column();
            self.advance();
            self.consume_label();
            Some(column)
        } else {
            None
        };
        let mut item_line = self.current_line();
        let mut left = self.parse_or_item(bullet)?;
        while *self.peek() == Token::Or {
            if self.paren_depth == 0 && self.current_line() != item_line {
                let column = self.current_column();
                let ends_list = match (bullet, self.list_col_stack.last()) {
                    (Some(bullet), _) => column < bullet,
                    (None, Some(&enclosing)) => column <= enclosing,
                    (None, None) => false,
                };
                if ends_list {
                    break;
                }
            }
            match bullet {
                Some(_) => self.advance(),
                None => self.advance_operator(Fixity::Infix)?,
            };
            let label = self.consume_label();
            item_line = self.current_line();
            let right = match bullet {
                None if *self.peek() == Token::And => {
                    let list = self.parse_and_list(false)?;
                    if *self.peek() == Token::And && !self.at_enclosing_bullet() {
                        return Err(self.junction_conflict());
                    }
                    list
                }
                _ => self.parse_or_item(bullet)?,
            };
            let right = wrap_with_label(right, label);
            left = Expr::Or(Box::new(left), Box::new(right));
        }
        match bullet {
            Some(column) => self.continue_list_by_infix(left, column, true),
            None => Ok(left),
        }
    }

    fn parse_or_item(&mut self, bullet: Option<u32>) -> Result<Expr> {
        match bullet {
            Some(column) => self.parse_bullet_item(column),
            None => self.parse_and(),
        }
    }

    /// One item of a junction list whose bullet is at `column`: a whole expression,
    /// implications included, that ends at the first token at or left of `column`.
    pub(super) fn parse_bullet_item(&mut self, column: u32) -> Result<Expr> {
        self.list_col_stack.push(column);
        let item = self.in_own_segment(Self::parse_implies);
        self.list_col_stack.pop();
        item
    }

    /// Whether the current token, outside parentheses, sits at or left of the bullet
    /// column of the innermost junction list being parsed: there it ends the list's
    /// current item, so an operator such as `=>` takes the whole list as its left
    /// operand, as in SANY.
    pub(super) fn at_enclosing_bullet(&self) -> bool {
        self.paren_depth == 0
            && self
                .list_col_stack
                .last()
                .is_some_and(|&bullet| self.current_column() <= bullet)
    }

    pub(super) fn parse_and_conjunct(&mut self, list_col: Option<u32>) -> Result<Expr> {
        let mut result = self.parse_comparison()?;
        while *self.peek() == Token::And {
            if let Some(lc) = list_col
                && self.paren_depth == 0
                && self.current_column() <= lc
            {
                break;
            }
            if self.paren_depth == 0
                && let Some(&ec) = self.list_col_stack.last()
                && self.current_column() <= ec
            {
                break;
            }
            self.advance_operator(Fixity::Infix)?;
            let right = self.parse_comparison()?;
            result = Expr::And(Box::new(result), Box::new(right));
        }
        Ok(result)
    }

    fn parse_infix_and_operand(&mut self, list_col: u32) -> Result<Expr> {
        let start_line = self.current_line();
        let mut item = self.parse_and_conjunct(Some(list_col))?;
        while *self.peek() == Token::Or {
            if self.paren_depth == 0
                && self.current_line() != start_line
                && self.current_column() <= list_col
            {
                break;
            }
            self.advance_operator(Fixity::Infix)?;
            let label = self.consume_label();
            let right = self.parse_and_conjunct(Some(list_col))?;
            let right = wrap_with_label(right, label);
            item = Expr::Or(Box::new(item), Box::new(right));
        }
        Ok(item)
    }

    fn parse_and(&mut self) -> Result<Expr> {
        self.parse_and_list(true)
    }

    fn parse_and_list(&mut self, continued_by_infix: bool) -> Result<Expr> {
        let mut list_anchor = None;
        if *self.peek() == Token::And {
            list_anchor = Some((self.current_column(), self.current_line()));
            self.advance();
            self.consume_label();
        }
        let bulleted = list_anchor.is_some();
        let mut left = if let Some((lc, _)) = list_anchor {
            self.parse_bullet_item(lc)?
        } else {
            self.parse_and_conjunct(None)?
        };
        loop {
            match self.peek() {
                Token::And => {
                    if self.paren_depth == 0
                        && let Some(&ec) = self.list_col_stack.last()
                        && self.current_column() <= ec
                    {
                        break;
                    }
                    if let Some((lc, _)) = list_anchor {
                        if self.paren_depth == 0 && self.current_column() != lc {
                            break;
                        }
                    } else {
                        list_anchor = Some((self.current_column(), self.current_line()));
                    }
                    if bulleted {
                        self.advance();
                    } else {
                        self.advance_operator(Fixity::Infix)?;
                    }
                    let label = self.consume_label();
                    let right = match list_anchor {
                        Some((lc, _)) if bulleted => self.parse_bullet_item(lc)?,
                        Some((lc, _)) => self.parse_infix_and_operand(lc)?,
                        None => self.parse_and_conjunct(None)?,
                    };
                    let right = wrap_with_label(right, label);
                    left = Expr::And(Box::new(left), Box::new(right));
                }
                Token::ActionCompose => {
                    self.advance_operator(Fixity::Infix)?;
                    let right = self.parse_and_conjunct(list_anchor.map(|(c, _)| c))?;
                    left = Expr::ActionCompose(Box::new(left), Box::new(right));
                }
                _ => break,
            }
        }
        match list_anchor {
            Some((bullet, _)) if bulleted && continued_by_infix => {
                self.continue_list_by_infix(left, bullet, false)
            }
            _ => Ok(left),
        }
    }

    /// A `/\` or `\/` at or left of a finished junction list's bullet, but right of
    /// any enclosing bullet, continues the expression as an infix operator whose
    /// left operand is the whole list, as in SANY. A `\/` is taken here only after a
    /// `\/` list (`continues_or`); after a `/\` list the disjunction it starts is
    /// parsed by the enclosing `parse_or`.
    fn continue_list_by_infix(
        &mut self,
        mut list: Expr,
        bullet: u32,
        continues_or: bool,
    ) -> Result<Expr> {
        let mut chain: Option<Token> = None;
        while self.paren_depth == 0
            && self.current_column() <= bullet
            && !self.at_enclosing_bullet()
        {
            let operator = self.peek().clone();
            let combine: fn(Box<Expr>, Box<Expr>) -> Expr = match operator {
                Token::And => Expr::And,
                Token::Or if continues_or => Expr::Or,
                _ => break,
            };
            if chain.as_ref().is_some_and(|taken| *taken != operator) {
                return Err(self.junction_conflict());
            }
            self.advance_operator(Fixity::Infix)?;
            let label = self.consume_label();
            let mut right = match operator {
                Token::Or if *self.peek() == Token::And => self.parse_and_list(false)?,
                Token::Or => self.parse_comparison()?,
                _ => self.parse_and_conjunct(None)?,
            };
            while *self.peek() == Token::ActionCompose {
                self.advance_operator(Fixity::Infix)?;
                let composed = self.parse_and_conjunct(None)?;
                right = Expr::ActionCompose(Box::new(right), Box::new(composed));
            }
            let mixed = match operator {
                Token::Or => Token::And,
                _ => Token::Or,
            };
            if *self.peek() == mixed && !self.at_enclosing_bullet() {
                return Err(self.junction_conflict());
            }
            list = combine(Box::new(list), Box::new(wrap_with_label(right, label)));
            chain = Some(operator);
        }
        Ok(list)
    }

    fn junction_conflict(&self) -> ParseError {
        ParseError::new("precedence conflict between `/\\` and `\\/`: parenthesize")
            .with_span(self.current_span())
    }

    pub(super) fn parse_single_expr(&mut self) -> Result<Expr> {
        self.parse_single_implies()
    }

    fn parse_single_implies(&mut self) -> Result<Expr> {
        self.in_own_segment(|parser| parser.parse_implication(Self::parse_single_or))
    }

    fn parse_single_or(&mut self) -> Result<Expr> {
        let mut left = self.parse_single_and()?;
        while *self.peek() == Token::Or {
            if self.at_enclosing_bullet() {
                break;
            }
            self.advance_operator(Fixity::Infix)?;
            let right = match self.consume_label() {
                Some(label) => wrap_with_label(self.parse_single_expr()?, Some(label)),
                None if *self.peek() == Token::And => {
                    let list = self.parse_single_and_list(false)?;
                    if *self.peek() == Token::And && !self.at_enclosing_bullet() {
                        return Err(self.junction_conflict());
                    }
                    list
                }
                None => self.parse_single_and()?,
            };
            left = Expr::Or(Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_single_and(&mut self) -> Result<Expr> {
        self.parse_single_and_list(true)
    }

    fn parse_single_and_list(&mut self, continued_by_infix: bool) -> Result<Expr> {
        if *self.peek() == Token::And {
            let anchor_col = self.current_column();
            self.advance();
            self.consume_label();
            let first_line = self.current_line();
            let mut left = self.parse_bullet_item(anchor_col)?;
            while *self.peek() == Token::And {
                let col = self.current_column();
                let line = self.current_line();
                if self.paren_depth == 0 && line != first_line && col != anchor_col {
                    break;
                }
                self.advance();
                let label = self.consume_label();
                let right = wrap_with_label(self.parse_bullet_item(anchor_col)?, label);
                left = Expr::And(Box::new(left), Box::new(right));
            }
            if !continued_by_infix {
                return Ok(left);
            }
            return self.continue_list_by_infix(left, anchor_col, false);
        }

        let mut left = self.parse_comparison()?;
        loop {
            match self.peek() {
                Token::And => {
                    if self.at_enclosing_bullet() {
                        break;
                    }
                    self.advance_operator(Fixity::Infix)?;
                    let right = match self.consume_label() {
                        Some(label) => wrap_with_label(self.parse_single_expr()?, Some(label)),
                        None => self.parse_comparison()?,
                    };
                    left = Expr::And(Box::new(left), Box::new(right));
                }
                Token::ActionCompose => {
                    self.advance_operator(Fixity::Infix)?;
                    let right = self.parse_comparison()?;
                    left = Expr::ActionCompose(Box::new(left), Box::new(right));
                }
                _ => break,
            }
        }
        Ok(left)
    }

    pub(super) fn parse_quantifier_body(&mut self) -> Result<Expr> {
        self.in_own_segment(|parser| parser.parse_implication(Self::parse_quantifier_or))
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
        let body = self.parse_quantifier_body()?;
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

    fn parse_quantifier_or(&mut self) -> Result<Expr> {
        let mut left = self.parse_quantifier_and()?;
        while *self.peek() == Token::Or {
            if self.at_enclosing_bullet() {
                break;
            }
            self.advance_operator(Fixity::Infix)?;
            let right = match self.consume_label() {
                Some(label) => wrap_with_label(self.parse_quantifier_body()?, Some(label)),
                None => self.parse_quantifier_and()?,
            };
            left = Expr::Or(Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_quantifier_and(&mut self) -> Result<Expr> {
        let mut left = self.parse_comparison()?;
        loop {
            match self.peek() {
                Token::And => {
                    if self.at_enclosing_bullet() {
                        break;
                    }
                    self.advance_operator(Fixity::Infix)?;
                    let right = match self.consume_label() {
                        Some(label) => wrap_with_label(self.parse_quantifier_body()?, Some(label)),
                        None => self.parse_comparison()?,
                    };
                    left = Expr::And(Box::new(left), Box::new(right));
                }
                Token::ActionCompose => {
                    self.advance_operator(Fixity::Infix)?;
                    let right = self.parse_comparison()?;
                    left = Expr::ActionCompose(Box::new(left), Box::new(right));
                }
                _ => break,
            }
        }
        Ok(left)
    }

    pub(super) fn parse_comparison(&mut self) -> Result<Expr> {
        if matches!(self.peek(), Token::Not) {
            self.advance_operator(Fixity::Prefix)?;
            let expr = self.parse_comparison()?;
            return Ok(Expr::Not(Box::new(expr)));
        }
        let left = self.parse_term()?;
        if let Some((name, _)) = self
            .peek_user_infix()
            .filter(|(_, operator)| operator.is_relation())
        {
            self.advance_operator(Fixity::Infix)?;
            let right = self.parse_term()?;
            return Ok(Expr::CustomOp(name, Box::new(left), Box::new(right)));
        }
        let combine: fn(Box<Expr>, Box<Expr>) -> Expr = match self.peek() {
            Token::Eq => Expr::Eq,
            Token::Neq => Expr::Neq,
            Token::Lt => Expr::Lt,
            Token::Le => Expr::Le,
            Token::Gt => Expr::Gt,
            Token::Ge => Expr::Ge,
            Token::In => Expr::In,
            Token::NotIn => Expr::NotIn,
            Token::Subseteq => Expr::Subset,
            Token::ProperSubset => Expr::ProperSubset,
            Token::Supseteq => |left, right| Expr::Subset(right, left),
            Token::ProperSupset => |left, right| Expr::ProperSubset(right, left),
            Token::SqSubseteq => Expr::SqSubseteq,
            _ => return Ok(left),
        };
        self.advance_operator(Fixity::Infix)?;
        let right = self.parse_term()?;
        Ok(combine(Box::new(left), Box::new(right)))
    }

    /// The user-definable infix operator at the current token, with its SANY
    /// precedence: a symbol only TLA+ users define (`++`, `\prec`), or a
    /// built-in one (`\o`, `:>`, `/`...) that a definition, an operator
    /// parameter or a constant of the module redefines.
    fn peek_user_infix(&self) -> Option<(Arc<str>, precedence::Operator)> {
        let token = self.peek();
        let name = match token {
            Token::CustomOp(name) => name.clone(),
            token => Self::infix_op_name(token).filter(|name| {
                self.user_infix_ops.contains(name)
                    || self.infix_params.contains(name)
                    || self.infix_constants.contains(name)
            })?,
        };
        let operator = precedence::operator(token, Fixity::Infix)?;
        let name = if self.infix_params.contains(&name) || self.infix_constants.contains(&name) {
            crate::ast::infix_key(&name)
        } else {
            name
        };
        Some((name, operator))
    }

    fn peek_term_operator(&self) -> Option<(precedence::Operator, TermOperator)> {
        if let Some((name, operator)) = self.peek_user_infix() {
            return operator
                .joins_terms()
                .then_some((operator, TermOperator::User(name)));
        }
        let combine = TermOperator::builtin(self.peek())?;
        let operator = precedence::operator(self.peek(), Fixity::Infix)?;
        Some((operator, combine))
    }

    /// A term: the operands of a relation, joined by the infix operators that
    /// bind tighter than the relations (`@@` through `^`). The operators nest by
    /// their SANY precedence ranges, so `1..2 \cup 4..5` is `(1..2) \cup (4..5)`
    /// and `7 % 2 * 3` is `7 % (2 * 3)`; combinations SANY rejects as
    /// precedence conflicts are reported by the operator segment.
    pub(super) fn parse_term(&mut self) -> Result<Expr> {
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
        let operand = self.parse_term_within(Some(operator))?;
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
                let expr = self.parse_unary()?;
                Ok(Expr::Not(Box::new(expr)))
            }
            Token::Minus if !self.at_infix_operator_call() => {
                self.advance_operator(Fixity::Prefix)?;
                let expr = self.parse_unary()?;
                Ok(Expr::Neg(Box::new(expr)))
            }
            Token::Domain => {
                self.advance_operator(Fixity::Prefix)?;
                let expr = self.parse_unary()?;
                Ok(Expr::Domain(Box::new(expr)))
            }
            Token::Subset => {
                self.advance_operator(Fixity::Prefix)?;
                let expr = self.parse_unary()?;
                Ok(Expr::Powerset(Box::new(expr)))
            }
            Token::BigUnion => {
                self.advance_operator(Fixity::Prefix)?;
                let expr = self.parse_unary()?;
                Ok(Expr::BigUnion(Box::new(expr)))
            }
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
                self.parse_postfix_ops(Expr::BagOfAll(Box::new(expr), Box::new(bag)))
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
                if matches!(&**name, "AA" | "EE") && self.unbounded_binders_at(1) =>
            {
                let quantifier = if &**name == "AA" {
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
                let inner = self.parse_unary()?;
                Ok(Expr::Eventually(Box::new(inner)))
            }
            Token::Always => {
                self.advance_operator(Fixity::Prefix)?;
                if *self.peek() == Token::LBracket {
                    self.advance();
                    let action = self.parse_expr()?;
                    self.expect(Token::RBracket)?;
                    self.expect(Token::Underscore)?;
                    let subscript = self.parse_subscript()?;
                    return Ok(Expr::BoxAction(Box::new(action), Box::new(subscript)));
                }
                if let Some(box_action) = self.parse_parenthesized_box_action() {
                    return Ok(box_action);
                }
                let inner = self.parse_unary()?;
                Ok(Expr::Always(Box::new(inner)))
            }
            Token::Enabled => {
                self.advance_operator(Fixity::Prefix)?;
                let action = self.parse_unary()?;
                Ok(Expr::EnabledOp(Box::new(action)))
            }
            _ => self.parse_postfix(),
        }
    }

    fn parse_parenthesized_box_action(&mut self) -> Option<Expr> {
        let start = self.pos;
        let outer_depth = self.paren_depth;
        let mut opened = 0;
        while *self.peek() == Token::LParen {
            self.advance();
            opened += 1;
        }
        let parsed = (opened > 0 && *self.peek() == Token::LBracket)
            .then(|| self.parse_box_action_in_parens(opened))
            .and_then(Result::ok);
        self.paren_depth = outer_depth;
        if parsed.is_none() {
            self.pos = start;
        }
        parsed
    }

    fn parse_box_action_in_parens(&mut self, opened: u32) -> Result<Expr> {
        self.paren_depth += opened;
        self.expect(Token::LBracket)?;
        let action = self.parse_expr()?;
        self.expect(Token::RBracket)?;
        self.expect(Token::Underscore)?;
        let subscript = self.parse_subscript()?;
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
            match self.peek() {
                Token::Prime => {
                    self.advance_operator(Fixity::Postfix)?;
                    expr = crate::substitution::prime_distribute(&expr, &self.constants);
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
        let name = match token {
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
        Some(Arc::from(name))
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
        let mut args = Vec::new();
        if *self.peek() == Token::LParen {
            self.advance();
            if *self.peek() != Token::RParen {
                args.push(self.parse_argument()?);
                while *self.peek() == Token::Comma {
                    self.advance();
                    args.push(self.parse_argument()?);
                }
            }
            self.expect(Token::RParen)?;
        }
        let instance = match expr {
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
        Ok(Expr::QualifiedCall(Box::new(instance), op_name, args))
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
        if let Some(arity) = super::builtin_arity(name) {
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
