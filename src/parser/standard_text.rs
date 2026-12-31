//! What the text of a module named like a standard module writes of that module. TLC takes such a
//! file next to the specification in place of its own. A definition that is the standard one
//! word for word stays the native operator, and any other counts as the file writes it.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::{Arc, LazyLock};

use crate::ast::infix_key;
use crate::lexer::{Lexer, NestedModuleBound, Token, builtin_operator};
use crate::span::Spanned;
use crate::stdlib::{EARLIER_DEFINITIONS, STANDARD_SOURCES};

/// A unit of a module, such as an `EXTENDS`, a `LOCAL INSTANCE` or a definition.
struct Unit {
    tokens: Range<usize>,
    /// The key of the operator that it defines, and not `LOCAL`.
    defines: Option<Arc<str>>,
}

/// The units of a standard module, of any release of TLC.
#[derive(Default)]
struct StandardText {
    units: Vec<Vec<Token>>,
    /// The operators that the current release defines.
    operators: BTreeSet<Arc<str>>,
}

static STANDARD_TEXTS: LazyLock<BTreeMap<&'static str, StandardText>> = LazyLock::new(|| {
    let mut texts: BTreeMap<&'static str, StandardText> = BTreeMap::new();
    let current = STANDARD_SOURCES.iter().map(|text| (text, true));
    let earlier = EARLIER_DEFINITIONS.iter().map(|text| (text, false));
    for ((module, source), is_current) in current.chain(earlier) {
        let tokens = Lexer::new(source).tokenize_spanned().unwrap_or_default();
        let text = texts.entry(module).or_default();
        for unit in units(&tokens) {
            text.units.push(values(&tokens[unit.tokens]));
            text.operators.extend(unit.defines.filter(|_| is_current));
        }
    }
    texts
});

fn values(tokens: &[Spanned<Token>]) -> Vec<Token> {
    tokens.iter().map(|token| token.value.clone()).collect()
}

fn is_unit(known: &StandardText, tokens: &[Spanned<Token>]) -> bool {
    known.units.iter().any(|unit| {
        let written = tokens.iter().map(|token| &token.value);
        unit.len() == tokens.len() && unit.iter().eq(written)
    })
}

/// Whether `source` is the standard module `module`, comments and the order of its units aside:
/// all its units are standard ones and it defines each operator of the module.
pub(crate) fn is_standard_text(module: &str, source: &str) -> bool {
    let Some(known) = STANDARD_TEXTS.get(module) else {
        return false;
    };
    let mut lexer = Lexer::new(source);
    let Ok(tokens) = lexer.tokenize_spanned() else {
        return false;
    };
    if !lexer.nested_module_bounds().is_empty() {
        return false;
    }
    let written = units(&tokens);
    let is_standard = |unit: &Unit| is_unit(known, &tokens[unit.tokens.clone()]);
    let defined: BTreeSet<&Arc<str>> = written.iter().filter_map(|u| u.defines.as_ref()).collect();
    let starts_module = written.first().is_some_and(|unit| unit.tokens.start == 0);
    starts_module
        && written.iter().all(is_standard)
        && known.operators.iter().all(|key| defined.contains(key))
}

/// The definitions that a module writes as the standard module of its name does.
#[derive(Default)]
pub(super) struct NativeDefinitions {
    /// Their tokens, in the order of the text.
    pub(super) tokens: Vec<Range<usize>>,
    /// The keys of the operators.
    pub(super) operators: BTreeSet<Arc<str>>,
}

/// The [`NativeDefinitions`] of the module `module` that `tokens` write. One that uses an operator
/// that the module defines in another way, or imports as another one, among `imported`, is none.
pub(super) fn native_definitions(
    module: &str,
    tokens: &[Spanned<Token>],
    bounds: &[NestedModuleBound],
    imported: &BTreeSet<Arc<str>>,
) -> NativeDefinitions {
    let mut native = NativeDefinitions::default();
    let Some(known) = STANDARD_TEXTS.get(module) else {
        return native;
    };
    let nested = bounds.iter().find_map(|bound| match bound {
        NestedModuleBound::Open(_, start) => Some(*start),
        NestedModuleBound::Close(_) => None,
    });
    let mut other: BTreeSet<Arc<str>> = imported.clone();
    for unit in units(tokens) {
        let written = &tokens[unit.tokens.clone()];
        let is_nested = nested
            .zip(written.last())
            .is_some_and(|(start, last)| last.span.end > start);
        let is_standard = !is_nested
            && is_unit(known, written)
            && !written
                .iter()
                .filter_map(|token| operator_key(&token.value))
                .any(|key| other.contains(&key));
        match unit.defines {
            Some(key) if is_standard => {
                native.operators.insert(key);
                native.tokens.push(unit.tokens);
            }
            _ if is_standard => {}
            _ => other.extend(names_given(written)),
        }
    }
    native
}

/// The names that the unit `written`, none of a standard module, can give a meaning: that of its
/// definition, or all it has when it declares some.
fn names_given(written: &[Spanned<Token>]) -> Vec<Arc<str>> {
    let first = written.first().map(|token| &token.value);
    if matches!(first, Some(Token::Variables | Token::Constants)) {
        return written
            .iter()
            .filter_map(|token| operator_key(&token.value))
            .collect();
    }
    let head = match first {
        Some(Token::Local) => 1,
        _ => 0,
    };
    defined_key(written, head).into_iter().collect()
}

/// The units of `tokens`. A definition or bound name inside a `LET` or brackets starts none.
fn units(tokens: &[Spanned<Token>]) -> Vec<Unit> {
    let mut starts = Vec::new();
    let mut depth = 0usize;
    for (at, token) in tokens.iter().enumerate() {
        match token.value {
            Token::Eof => {
                starts.push(at);
                break;
            }
            Token::Let | Token::LParen | Token::LBrace | Token::LBracket | Token::LAngle => {
                depth += 1
            }
            Token::Def | Token::RParen | Token::RBrace | Token::RBracket | Token::RAngle => {
                depth = depth.saturating_sub(1);
            }
            _ if depth == 0 && starts_unit(tokens, at) => starts.push(at),
            _ => {}
        }
    }
    starts
        .windows(2)
        .map(|bounds| Unit {
            tokens: bounds[0]..bounds[1],
            defines: defined_key(tokens, bounds[0]),
        })
        .collect()
}

fn starts_unit(tokens: &[Spanned<Token>], at: usize) -> bool {
    let before = at.checked_sub(1).map(|before| &tokens[before].value);
    match tokens[at].value {
        Token::Extends
        | Token::Variables
        | Token::Constants
        | Token::Assume
        | Token::Axiom
        | Token::Theorem
        | Token::Lemma
        | Token::Recursive
        | Token::Local => true,
        Token::Instance => !matches!(before, Some(Token::Local | Token::EqEq)),
        _ => {
            let is_inside = before.is_some_and(|before| {
                matches!(before, Token::Local | Token::Dot) || infix_operator(before).is_some()
            });
            !is_inside && defined_key(tokens, at).is_some()
        }
    }
}

/// The key of the operator whose definition starts at `at`, without a `LOCAL`.
fn defined_key(tokens: &[Spanned<Token>], at: usize) -> Option<Arc<str>> {
    let value = |at: usize| tokens.get(at).map(|token| &token.value);
    let is_name = |at: usize| value(at).is_some_and(|token| name(token).is_some());
    if value(at) == Some(&Token::Minus)
        && value(at + 1) == Some(&Token::Dot)
        && is_name(at + 2)
        && value(at + 3) == Some(&Token::EqEq)
    {
        return Some(infix_key("-."));
    }
    let defined = name(value(at)?)?;
    let after = match value(at + 1)? {
        Token::LParen | Token::LBracket => after_group(tokens, at + 1)?,
        _ => at + 1,
    };
    if value(after) == Some(&Token::EqEq) {
        return Some(defined);
    }
    let infix = infix_operator(value(at + 1)?)?;
    (is_name(at + 2) && value(at + 3) == Some(&Token::EqEq)).then_some(infix)
}

/// The index after the bracket that closes the one at `open`.
fn after_group(tokens: &[Spanned<Token>], open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (at, token) in tokens.iter().enumerate().skip(open) {
        match token.value {
            Token::LParen | Token::LBracket => depth += 1,
            Token::RParen | Token::RBracket => {
                depth -= 1;
                if depth == 0 {
                    return Some(at + 1);
                }
            }
            _ => {}
        }
    }
    None
}

fn name(token: &Token) -> Option<Arc<str>> {
    match token {
        Token::Ident(name) => Some(name.clone()),
        token => builtin_operator(token).map(|(name, _)| crate::intern::intern(name)),
    }
}

/// The key of the infix operator `token`.
fn infix_operator(token: &Token) -> Option<Arc<str>> {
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
        token => return super::Parser::infix_op_name(token),
    };
    Some(infix_key(symbol))
}

fn operator_key(token: &Token) -> Option<Arc<str>> {
    name(token).or_else(|| infix_operator(token))
}
