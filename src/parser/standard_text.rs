//! What the text of a module named like a standard module writes of that module. TLC takes such a
//! file next to the specification in place of its own. A definition that is the standard one
//! word for word, and whose operators are the standard ones too, stays the native operator, and any
//! other counts as the file writes it. Only a symbol that tla-rs cannot redefine always has its
//! standard meaning ([`NativeDefinitions::own_symbols`]).

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::{Arc, LazyLock};

use super::REDEFINABLE_INFIX_SYMBOLS;
use crate::ast::{infix_key, infix_symbol, replaced_module_key};
use crate::lexer::{Lexer, NestedModuleBound, Token, builtin_operator};
use crate::span::Spanned;
use crate::stdlib::{BOOK_SOURCES, EARLIER_DEFINITIONS, STANDARD_SOURCES, gives};

/// A unit of a module, such as an `EXTENDS`, a `LOCAL INSTANCE` or a definition.
struct Unit {
    tokens: Range<usize>,
    /// The key of the operator, or the name of the instance, that it defines.
    defines: Option<Arc<str>>,
    is_local: bool,
    /// What it gives a meaning: what it defines, or all it has when it declares names.
    names: Vec<Arc<str>>,
}

/// The units of a standard module, of any release of TLC.
#[derive(Default)]
struct StandardText {
    units: Vec<Vec<Token>>,
    /// The operators that the current release defines for the modules that import it.
    operators: BTreeSet<Arc<str>>,
    /// What the current release has besides definitions: its imports.
    imports: Vec<Vec<Token>>,
    /// The names that a release defines and that are none of the operators tla-rs implements, such
    /// as the `Sum` of Bags: only the text gives them a meaning.
    helpers: BTreeSet<Arc<str>>,
}

static STANDARD_TEXTS: LazyLock<BTreeMap<&'static str, StandardText>> = LazyLock::new(|| {
    let mut texts: BTreeMap<&'static str, StandardText> = BTreeMap::new();
    let current = STANDARD_SOURCES.iter().map(|text| (text, true));
    let earlier = EARLIER_DEFINITIONS.iter().map(|text| (text, false));
    for ((module, source), is_current) in current.chain(earlier) {
        let tokens = tokens_of(&mut Lexer::new(source)).unwrap_or_default();
        let text = texts.entry(module).or_default();
        for unit in units(&tokens) {
            let written = values(&tokens[unit.tokens]);
            match unit.defines {
                Some(name) if !is_implemented(&name) => {
                    text.helpers.insert(name);
                }
                Some(key) if is_current && !unit.is_local => {
                    text.operators.insert(key);
                }
                None if is_current => text.imports.push(written.clone()),
                _ => {}
            }
            text.units.push(written);
        }
    }
    texts
});

/// Whether tla-rs implements an operator of a standard module with the key `key`.
fn is_implemented(key: &str) -> bool {
    infix_symbol(key).is_some() || super::builtin_arity(key).is_some()
}

/// The tokens of the text of `lexer` as the parser starts with them.
fn tokens_of(lexer: &mut Lexer<'_>) -> Option<Vec<Spanned<Token>>> {
    let mut tokens = lexer.tokenize_spanned().ok()?;
    super::standard_names::name_qualified(&mut tokens);
    Some(tokens)
}

fn values(tokens: &[Spanned<Token>]) -> Vec<Token> {
    tokens.iter().map(|token| token.value.clone()).collect()
}

fn is_written(unit: &[Token], tokens: &[Spanned<Token>]) -> bool {
    unit.len() == tokens.len() && unit.iter().eq(tokens.iter().map(|token| &token.value))
}

/// Which of `units` are units of the standard module `known` and mean the same: each name in them
/// that a binder in them does not bind is that of a standard operator, neither defined in another
/// way nor among the `imported` ones, or of a helper that the module defines before as the
/// standard one does. `imported` also has the [`replaced_module_key`] of the modules that are not
/// those the standard text means.
fn standard_units(
    known: &StandardText,
    tokens: &[Spanned<Token>],
    units: &[Unit],
    imported: &BTreeSet<Arc<str>>,
) -> Vec<bool> {
    let mut writers: BTreeMap<&Arc<str>, Vec<usize>> = BTreeMap::new();
    for (at, unit) in units.iter().enumerate() {
        for name in &unit.names {
            writers.entry(name).or_default().push(at);
        }
    }
    let is_known = |unit: &Unit| {
        let written = &tokens[unit.tokens.clone()];
        let is_replaced = |module: &Arc<str>| imported.contains(&replaced_module_key(module));
        known.units.iter().any(|unit| is_written(unit, written))
            && !(unit.defines.is_some() && imported_modules(written).iter().any(is_replaced))
    };
    let used: Vec<BTreeSet<Arc<str>>> = units
        .iter()
        .map(|unit| {
            let names = tokens[unit.tokens.clone()].iter();
            names
                .filter_map(|token| operator_key(&token.value))
                .filter(|name| is_implemented(name) || known.helpers.contains(name))
                .collect()
        })
        .collect();
    let mut is_standard: Vec<bool> = units.iter().map(is_known).collect();
    loop {
        let has_meaning = |at: usize, name: &Arc<str>| {
            let is_before =
                |writer: &usize| *writer == at || (*writer < at && is_standard[*writer]);
            !imported.contains(name)
                && match writers.get(name) {
                    Some(writers) => writers.iter().all(is_before),
                    None => !known.helpers.contains(name),
                }
        };
        let kept: Vec<bool> = (0..units.len())
            .map(|at| is_standard[at] && used[at].iter().all(|name| has_meaning(at, name)))
            .collect();
        if kept == is_standard {
            return kept;
        }
        is_standard = kept;
    }
}

/// The modules that `source` imports when it is the standard module `module`, of any release or of
/// the book "Specifying Systems", comments aside, or a module of [`BOOK_SOURCES`]; `None` when it
/// is another text.
pub(crate) fn standard_text_imports(module: &str, source: &str) -> Option<BTreeSet<Arc<str>>> {
    let mut lexer = Lexer::new(source);
    let tokens = tokens_of(&mut lexer)?;
    let written = units(&tokens);
    let imports = || {
        let mut modules = BTreeSet::new();
        for unit in &written {
            modules.append(&mut imported_modules(&tokens[unit.tokens.clone()]));
        }
        modules
    };
    if let Some((_, text)) = BOOK_SOURCES.iter().find(|(name, _)| *name == module) {
        let known = tokens_of(&mut Lexer::new(text))?;
        return is_written(&values(&known), &tokens).then(imports);
    }
    let known = STANDARD_TEXTS.get(module)?;
    let is_whole = lexer.nested_module_bounds().is_empty()
        && written.first().is_some_and(|unit| unit.tokens.start == 0);
    let has = |import: &Vec<Token>| {
        let mut units = written.iter();
        units.any(|unit| is_written(import, &tokens[unit.tokens.clone()]))
    };
    let defined: BTreeSet<&Arc<str>> = written.iter().filter_map(|u| u.defines.as_ref()).collect();
    let is_standard = is_whole
        && known.imports.iter().all(has)
        && known.operators.iter().all(|key| defined.contains(key))
        && standard_units(known, &tokens, &written, &BTreeSet::new())
            .into_iter()
            .all(|is_standard| is_standard);
    is_standard.then(imports)
}

/// The definitions of a module named like a standard one that are left to the native operators.
#[derive(Default)]
pub(super) struct NativeDefinitions {
    /// Their tokens, in the order of the text.
    pub(super) tokens: Vec<Range<usize>>,
    /// The keys of the operators that the modules importing this one see.
    pub(super) operators: BTreeSet<Arc<str>>,
    /// The standard operators that the ones with the standard text use.
    pub(super) used: BTreeSet<&'static str>,
    /// The keys of those with another text: symbols of the standard module that tla-rs cannot
    /// redefine.
    pub(super) own_symbols: BTreeSet<Arc<str>>,
    /// The named instances that nothing else in the module uses.
    pub(super) instances: BTreeSet<Arc<str>>,
}

/// The [`NativeDefinitions`] of the module `module` that `tokens` write, as [`standard_units`]
/// tells with `imported`.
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
    let nested = super::standard_names::module_ranges(bounds);
    let (inner, units): (Vec<Unit>, Vec<Unit>) = units(tokens).into_iter().partition(|unit| {
        let start = tokens[unit.tokens.start].span.start;
        nested.iter().any(|range| range.contains(&start))
    });
    let is_standard = standard_units(known, tokens, &units, imported);
    let mut kept: Vec<Unit> = inner;
    for (unit, is_standard) in units.into_iter().zip(is_standard) {
        let written = &tokens[unit.tokens.clone()];
        let Some(key) = unit.defines.as_ref().filter(|key| is_implemented(key)) else {
            kept.push(unit);
            continue;
        };
        if is_standard {
            let operators = written
                .iter()
                .filter_map(|token| builtin_operator(&token.value));
            native.used.extend(operators.map(|(name, _)| name));
        } else if is_fixed_symbol(module, key) {
            native.own_symbols.insert(key.clone());
        } else {
            kept.push(unit);
            continue;
        }
        native
            .instances
            .extend(written.iter().filter_map(|token| name(&token.value)));
        native
            .operators
            .extend((!unit.is_local).then(|| key.clone()));
        native.tokens.push(unit.tokens);
    }
    let is_instance = |unit: &&Unit| {
        unit.defines.is_some() && !imported_modules(&tokens[unit.tokens.clone()]).is_empty()
    };
    let instances: BTreeSet<Arc<str>> = kept
        .iter()
        .filter(is_instance)
        .filter_map(|unit| unit.defines.clone())
        .collect();
    let used_elsewhere: BTreeSet<Arc<str>> = kept
        .iter()
        .flat_map(|unit| {
            let names = tokens[unit.tokens.clone()].iter();
            names
                .filter_map(|token| name(&token.value))
                .filter(|name| unit.defines.as_ref() != Some(name))
        })
        .collect();
    native
        .instances
        .retain(|name| instances.contains(name) && !used_elsewhere.contains(name));
    native
}

/// Whether `key` is that of a symbol which the standard module `module` defines, or extends, and
/// which tla-rs reads as the native operator in every module.
fn is_fixed_symbol(module: &str, key: &Arc<str>) -> bool {
    infix_symbol(key).is_some_and(|symbol| !REDEFINABLE_INFIX_SYMBOLS.contains(&symbol))
        && STANDARD_TEXTS
            .iter()
            .any(|(writer, text)| gives(module, writer, key) && text.operators.contains(key))
}

/// The modules that the unit `tokens` names in an `EXTENDS` or `INSTANCE`.
fn imported_modules(tokens: &[Spanned<Token>]) -> BTreeSet<Arc<str>> {
    let mut modules = BTreeSet::new();
    let mut keyword = None;
    for token in tokens {
        keyword = match (&token.value, keyword) {
            (import @ (Token::Extends | Token::Instance), _) => Some(import),
            (Token::Ident(name), Some(import)) => {
                modules.insert(name.clone());
                Some(import).filter(|import| **import == Token::Extends)
            }
            (Token::Comma, import) => import,
            _ => None,
        };
    }
    modules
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
        .map(|bounds| unit(tokens, bounds[0]..bounds[1]))
        .collect()
}

fn unit(tokens: &[Spanned<Token>], range: Range<usize>) -> Unit {
    let written = &tokens[range.clone()];
    let first = &written[0].value;
    let is_local = *first == Token::Local;
    let is_statement = matches!(
        first,
        Token::Assume | Token::Axiom | Token::Theorem | Token::Lemma
    );
    let named = defined_key(written, usize::from(is_local || is_statement));
    let names = match first {
        Token::Variables | Token::Constants => written
            .iter()
            .filter_map(|token| operator_key(&token.value))
            .collect(),
        _ => named.iter().cloned().collect(),
    };
    Unit {
        tokens: range,
        defines: named.filter(|_| !is_statement),
        is_local,
        names,
    }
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
