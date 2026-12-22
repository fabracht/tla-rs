use crate::lexer::Token;
use crate::span::Span;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Fixity {
    Prefix,
    Infix,
    Postfix,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Operator {
    pub(super) symbol: &'static str,
    fixity: Fixity,
    low: u8,
    high: u8,
    left_associative: bool,
}

impl Operator {
    const fn new(symbol: &'static str, fixity: Fixity, low: u8, high: u8, left: bool) -> Self {
        Self {
            symbol,
            fixity,
            low,
            high,
            left_associative: left,
        }
    }

    /// How tightly the operator binds its operands: the low end of its range.
    pub(super) fn binding(self) -> u8 {
        self.low
    }

    fn reduces_before(self, incoming: Operator) -> bool {
        self.low > incoming.high || (self == incoming && self.left_associative)
    }

    pub(super) fn shifts_before(self, incoming: Operator) -> bool {
        self.high < incoming.low
    }

    /// Whether this is an infix relation such as `=`, `\in` or `\prec`.
    pub(super) fn is_relation(self) -> bool {
        self.fixity == Fixity::Infix && self.low == RELATION && self.high == RELATION
    }

    /// Whether this infix operator binds tighter than the relations, so it
    /// joins the operands of a relation (`@@`, `:>`, `\cup`, `..`, `+`, `^`...).
    pub(super) fn joins_terms(self) -> bool {
        self.fixity == Fixity::Infix && self.low > RELATION
    }
}

const RELATION: u8 = 5;

const fn infix(symbol: &'static str, low: u8, high: u8, left: bool) -> Operator {
    Operator::new(symbol, Fixity::Infix, low, high, left)
}

const fn relation(symbol: &'static str) -> Operator {
    infix(symbol, RELATION, RELATION, false)
}

const fn prefix(symbol: &'static str, low: u8, high: u8) -> Operator {
    Operator::new(symbol, Fixity::Prefix, low, high, false)
}

const PREFIX_MINUS: Operator = prefix("-", 12, 12);

const fn postfix(symbol: &'static str) -> Operator {
    Operator::new(symbol, Fixity::Postfix, 15, 15, false)
}

pub(super) fn operator(token: &Token, fixity: Fixity) -> Option<Operator> {
    match fixity {
        Fixity::Infix => infix_operator(token),
        Fixity::Prefix => prefix_operator(token),
        Fixity::Postfix => postfix_operator(token),
    }
}

fn prefix_operator(token: &Token) -> Option<Operator> {
    Some(match token {
        Token::Not => prefix("~", 4, 4),
        Token::Always => prefix("[]", 4, 15),
        Token::Eventually => prefix("<>", 4, 15),
        Token::Enabled => prefix("ENABLED", 4, 15),
        Token::Unchanged => prefix("UNCHANGED", 4, 15),
        Token::Subset => prefix("SUBSET", 8, 8),
        Token::BigUnion => prefix("UNION", 8, 8),
        Token::Domain => prefix("DOMAIN", 9, 9),
        Token::Minus => PREFIX_MINUS,
        _ => return None,
    })
}

fn postfix_operator(token: &Token) -> Option<Operator> {
    Some(match token {
        Token::Prime => postfix("'"),
        Token::TransitiveClosure => postfix("^+"),
        Token::ReflexiveTransitiveClosure => postfix("^*"),
        _ => return None,
    })
}

fn infix_operator(token: &Token) -> Option<Operator> {
    Some(match token {
        Token::Implies => infix("=>", 1, 1, false),
        Token::Equiv => infix("<=>", 2, 2, false),
        Token::LeadsTo => infix("~>", 2, 2, false),
        Token::And => infix("/\\", 3, 3, true),
        Token::Or => infix("\\/", 3, 3, true),
        Token::Eq => relation("="),
        Token::Neq => relation("#"),
        Token::Lt => relation("<"),
        Token::Le => relation("<="),
        Token::Gt => relation(">"),
        Token::Ge => relation(">="),
        Token::In => relation("\\in"),
        Token::NotIn => relation("\\notin"),
        Token::Subseteq => relation("\\subseteq"),
        Token::ProperSubset => relation("\\subset"),
        Token::Supseteq => relation("\\supseteq"),
        Token::ProperSupset => relation("\\supset"),
        Token::SqSubseteq => relation("\\sqsubseteq"),
        Token::ActionCompose => infix("\\cdot", 5, 14, true),
        Token::AtAt => infix("@@", 6, 6, true),
        Token::ColonGt => infix(":>", 7, 7, false),
        Token::SetMinus => infix("\\", 8, 8, false),
        Token::Intersect => infix("\\cap", 8, 8, true),
        Token::Union => infix("\\cup", 8, 8, true),
        Token::DotDot => infix("..", 9, 9, false),
        Token::Dollar => infix("$", 9, 13, true),
        Token::Plus => infix("+", 10, 10, true),
        Token::BagAdd => infix("(+)", 10, 10, true),
        Token::Times => infix("\\X", 10, 13, true),
        Token::Mod => infix("%", 10, 11, false),
        Token::Pipe => infix("|", 10, 11, true),
        Token::Minus => infix("-", 11, 11, true),
        Token::BagSub => infix("(-)", 11, 11, true),
        Token::Star => infix("*", 13, 13, true),
        Token::Slash => infix("/", 13, 13, false),
        Token::Div => infix("\\div", 13, 13, false),
        Token::Ampersand => infix("&", 13, 13, true),
        Token::Concat => infix("\\o", 13, 13, true),
        Token::Caret => infix("^", 14, 14, false),
        Token::CustomOp(name) => return custom_infix_operator(name),
        _ => return None,
    })
}

fn custom_infix_operator(name: &str) -> Option<Operator> {
    Some(match name {
        "::=" => relation("::="),
        ":=" => relation(":="),
        "=|" => relation("=|"),
        "-|" => relation("-|"),
        "|-" => relation("|-"),
        "|=" => relation("|="),
        "approx" => relation("\\approx"),
        "asymp" => relation("\\asymp"),
        "cong" => relation("\\cong"),
        "doteq" => relation("\\doteq"),
        "gg" => relation("\\gg"),
        "ll" => relation("\\ll"),
        "prec" => relation("\\prec"),
        "preceq" => relation("\\preceq"),
        "propto" => relation("\\propto"),
        "sim" => relation("\\sim"),
        "simeq" => relation("\\simeq"),
        "sqsubset" => relation("\\sqsubset"),
        "sqsupset" => relation("\\sqsupset"),
        "sqsupseteq" => relation("\\sqsupseteq"),
        "succ" => relation("\\succ"),
        "succeq" => relation("\\succeq"),
        "<:" => infix("<:", 7, 7, false),
        "..." => infix("...", 9, 9, false),
        "!!" => infix("!!", 9, 13, false),
        "##" => infix("##", 9, 13, true),
        "$$" => infix("$$", 9, 13, true),
        "??" => infix("??", 9, 13, true),
        "uplus" => infix("\\uplus", 9, 13, true),
        "sqcap" => infix("\\sqcap", 9, 13, true),
        "sqcup" => infix("\\sqcup", 9, 13, true),
        "wr" => infix("\\wr", 9, 14, false),
        "++" => infix("++", 10, 10, true),
        "%%" => infix("%%", 10, 11, true),
        "||" => infix("||", 10, 11, true),
        "--" => infix("--", 11, 11, true),
        "&&" => infix("&&", 13, 13, true),
        "**" => infix("**", 13, 13, true),
        "//" => infix("//", 13, 13, false),
        "odot" => infix("(.)", 13, 13, true),
        "oslash" => infix("(/)", 13, 13, false),
        "otimes" => infix("(\\X)", 13, 13, true),
        "bigcirc" => infix("\\bigcirc", 13, 13, true),
        "bullet" => infix("\\bullet", 13, 13, true),
        "star" => infix("\\star", 13, 13, true),
        "^^" => infix("^^", 14, 14, false),
        _ => return None,
    })
}

#[derive(Clone, Copy, Debug)]
pub(super) struct OperatorUse {
    pub(super) operator: Operator,
    pub(super) span: Span,
}

#[derive(Clone, Default)]
pub(crate) struct OperatorSegment {
    pending: Vec<OperatorUse>,
    labeled: bool,
}

impl OperatorSegment {
    pub(super) fn mark_labeled(&mut self) {
        self.labeled = true;
    }

    pub(super) fn take(&mut self, incoming: OperatorUse) -> Option<OperatorUse> {
        if self.labeled {
            return None;
        }
        if incoming.operator == PREFIX_MINUS {
            if let Some(&left) = self.pending.last()
                && left.operator.low > incoming.operator.high
            {
                return Some(left);
            }
        } else if incoming.operator.fixity != Fixity::Prefix {
            while let Some(&left) = self.pending.last() {
                if left.operator.reduces_before(incoming.operator) {
                    self.pending.pop();
                } else if left.operator.shifts_before(incoming.operator) {
                    break;
                } else {
                    return Some(left);
                }
            }
        }
        if incoming.operator.fixity != Fixity::Postfix {
            self.pending.push(incoming);
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn conflicts(tokens: &[(Token, Fixity)]) -> Option<(&'static str, &'static str)> {
        let mut segment = OperatorSegment::default();
        tokens.iter().find_map(|(token, fixity)| {
            let operator = operator(token, *fixity).expect("ranked operator");
            let used = OperatorUse {
                operator,
                span: Span::empty(),
            };
            segment
                .take(used)
                .map(|left| (left.operator.symbol, operator.symbol))
        })
    }

    #[test]
    fn overlapping_ranges_conflict_and_disjoint_ones_do_not() {
        use Fixity::{Infix, Postfix, Prefix};
        assert_eq!(
            conflicts(&[(Token::Mod, Infix), (Token::Plus, Infix)]),
            Some(("%", "+"))
        );
        assert_eq!(
            conflicts(&[(Token::Mod, Infix), (Token::Star, Infix)]),
            None
        );
        assert_eq!(
            conflicts(&[(Token::Minus, Infix), (Token::Plus, Infix)]),
            None
        );
        assert_eq!(
            conflicts(&[(Token::Plus, Infix), (Token::Minus, Infix)]),
            None
        );
        assert_eq!(
            conflicts(&[(Token::Star, Infix), (Token::Star, Infix)]),
            None
        );
        assert_eq!(
            conflicts(&[(Token::Caret, Infix), (Token::Caret, Infix)]),
            Some(("^", "^"))
        );
        assert_eq!(
            conflicts(&[(Token::Unchanged, Prefix), (Token::Eq, Infix)]),
            Some(("UNCHANGED", "="))
        );
        assert_eq!(
            conflicts(&[(Token::Enabled, Prefix), (Token::Prime, Postfix)]),
            Some(("ENABLED", "'"))
        );
        assert_eq!(conflicts(&[(Token::Not, Prefix), (Token::Eq, Infix)]), None);
        assert_eq!(
            conflicts(&[(Token::Eq, Infix), (Token::Not, Prefix), (Token::Eq, Infix)]),
            None
        );
        assert_eq!(
            conflicts(&[(Token::And, Infix), (Token::Or, Infix)]),
            Some(("/\\", "\\/"))
        );
        assert_eq!(
            conflicts(&[(Token::Star, Infix), (Token::Minus, Prefix)]),
            Some(("*", "-"))
        );
        assert_eq!(
            conflicts(&[(Token::Mod, Infix), (Token::Minus, Prefix)]),
            None
        );
        assert_eq!(
            conflicts(&[(Token::Not, Prefix), (Token::Minus, Prefix)]),
            None
        );
    }

    #[test]
    fn subset_union_and_domain_have_the_ranges_of_current_sany() {
        use Fixity::{Infix, Prefix};
        assert_eq!(
            conflicts(&[(Token::Subset, Prefix), (Token::Union, Infix)]),
            Some(("SUBSET", "\\cup"))
        );
        assert_eq!(
            conflicts(&[(Token::BigUnion, Prefix), (Token::SetMinus, Infix)]),
            Some(("UNION", "\\"))
        );
        assert_eq!(
            conflicts(&[(Token::Domain, Prefix), (Token::DotDot, Infix)]),
            Some(("DOMAIN", ".."))
        );
        assert_eq!(
            conflicts(&[(Token::Subset, Prefix), (Token::Times, Infix)]),
            None
        );
        assert_eq!(
            conflicts(&[(Token::Domain, Prefix), (Token::SetMinus, Infix)]),
            None
        );
    }
}
