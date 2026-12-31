//! What the text of a module named like a standard module writes of that module. TLC takes such a
//! file next to the specification in place of its own. A definition that is the standard one, up to
//! the names it binds and to parentheses, and whose operators are the standard ones too, stays the
//! native operator, and any other counts as the file writes it. Only a symbol that tla-rs cannot
//! redefine always has its standard meaning ([`NativeDefinitions::own_symbols`]).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::{Arc, OnceLock};

use super::{Parser, REDEFINABLE_INFIX_SYMBOLS, Result};
use crate::ast::{Expr, infix_key, infix_symbol, replaced_module_key};
use crate::lexer::{Token, builtin_operator};
use crate::span::{Span, Spanned};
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

/// What a unit says, whatever the names it binds and the parentheses in it.
#[derive(PartialEq)]
enum Content {
    /// The definition of the operator `key`. Each name that it binds is the number of binders
    /// around it. The one of an operator that tla-rs does not implement is the same with a `LOCAL`.
    Definition {
        key: Arc<str>,
        is_local: bool,
        params: Vec<Arc<str>>,
        body: Expr,
    },
    /// The tokens of any other unit.
    Other(Vec<Token>),
}

/// A unit of a standard module, and the names in it that tla-rs implements or that are
/// [`StandardText::helpers`].
struct KnownUnit {
    content: Content,
    used: BTreeSet<Arc<str>>,
}

/// The units of a standard module, of any release of TLC or of the book "Specifying Systems".
#[derive(Default)]
struct StandardText {
    units: Vec<KnownUnit>,
    /// The operators that the current release defines for the modules that import it.
    operators: BTreeSet<Arc<str>>,
    /// What the current release has besides definitions: its imports.
    imports: Vec<Content>,
    /// The names that a release defines and that are none of the operators tla-rs implements, such
    /// as the `Sum` of Bags: only the text gives them a meaning.
    helpers: BTreeSet<Arc<str>>,
}

impl StandardText {
    /// The text of the standard module `module`, read when it is first asked for.
    fn of(module: &str) -> Option<&'static Self> {
        static TEXTS: [OnceLock<StandardText>; STANDARD_SOURCES.len()] =
            [const { OnceLock::new() }; STANDARD_SOURCES.len()];
        let at = STANDARD_SOURCES
            .iter()
            .position(|(name, _)| *name == module)?;
        Some(TEXTS[at].get_or_init(|| Self::read(module)))
    }

    fn read(module: &str) -> Self {
        let mut text = Self::default();
        let mut names: Vec<BTreeSet<Arc<str>>> = Vec::new();
        let current = STANDARD_SOURCES.iter().map(|source| (source, true));
        let earlier = EARLIER_DEFINITIONS.iter().map(|source| (source, false));
        for ((_, source), is_current) in current
            .chain(earlier)
            .filter(|((name, _), _)| *name == module)
        {
            let Ok(parser) = Parser::new(source) else {
                continue;
            };
            let reader = UnitReader::of(&parser);
            for unit in units(&parser.tokens) {
                let tokens = &parser.tokens[unit.tokens.clone()];
                match unit.defines.clone() {
                    Some(name) if !is_implemented(&name) => {
                        text.helpers.insert(name);
                    }
                    Some(key) if is_current && !unit.is_local => {
                        text.operators.insert(key);
                    }
                    None if is_current => text.imports.push(reader.content(&unit, tokens)),
                    _ => {}
                }
                let used = tokens.iter().filter_map(|token| operator_key(&token.value));
                names.push(used.collect());
                text.units.push(KnownUnit {
                    content: reader.content(&unit, tokens),
                    used: BTreeSet::new(),
                });
            }
        }
        for (unit, names) in text.units.iter_mut().zip(names) {
            let is_used = |name: &Arc<str>| is_implemented(name) || text.helpers.contains(name);
            unit.used = names.into_iter().filter(is_used).collect();
        }
        text
    }

    fn unit(&self, content: &Content) -> Option<&KnownUnit> {
        self.units.iter().find(|unit| unit.content == *content)
    }
}

/// Reads the [`Content`] of the units of a text.
struct UnitReader(Parser);

impl UnitReader {
    /// For the units of the text that `parser` is at the start of, whatever a cfg replaces in it.
    fn of(parser: &Parser) -> Self {
        Self(Parser {
            tokens: Vec::new(),
            nested_module_bounds: Vec::new(),
            operator_overrides: BTreeMap::new(),
            ..parser.clone()
        })
    }

    fn content(&self, unit: &Unit, tokens: &[Spanned<Token>]) -> Content {
        let definition = unit.defines.as_ref().and_then(|key| {
            let (params, body) = self.definition(tokens, usize::from(unit.is_local))?;
            Some(Content::Definition {
                key: key.clone(),
                is_local: unit.is_local && is_implemented(key),
                params,
                body,
            })
        });
        definition.unwrap_or_else(|| {
            Content::Other(tokens.iter().map(|token| token.value.clone()).collect())
        })
    }

    /// The parameters and the body of the operator whose definition starts at `at`, the names that
    /// they bind numbered. `None` for a function, an instance and what does not parse.
    fn definition(&self, tokens: &[Spanned<Token>], at: usize) -> Option<(Vec<Arc<str>>, Expr)> {
        let mut tokens = tokens.to_vec();
        let end = tokens.last()?.span.end;
        tokens.push(Spanned::new(Token::Eof, Span::new(end, end)));
        let nothing = (&BTreeSet::new(), &BTreeMap::new());
        super::standard_names::name_own(&mut tokens, &[], nothing.0, nothing.1);
        let mut parser = Parser {
            tokens,
            ..self.0.clone()
        };
        let (params, body) = parser.standard_definition(at).ok()?;
        let is_read = *parser.peek() == Token::Eof && parser.integer_slash.is_none();
        is_read.then(|| crate::substitution::with_numbered_binders(&params, &body))
    }
}

impl Parser {
    fn standard_definition(&mut self, at: usize) -> Result<(Vec<Arc<str>>, Expr)> {
        self.pos = at;
        let params = if *self.peek() == Token::Minus && *self.peek_n(1) == Token::Dot {
            self.pos += 2;
            vec![self.expect_ident()?]
        } else if infix_operator(self.peek_n(1)).is_some() {
            let left = self.expect_ident()?;
            self.advance();
            vec![left, self.expect_ident()?]
        } else {
            self.advance();
            match *self.peek() == Token::LParen {
                true => {
                    self.advance();
                    let params = self.parse_operator_params()?;
                    self.expect(Token::RParen)?;
                    params
                }
                false => Vec::new(),
            }
        };
        self.expect(Token::EqEq)?;
        Ok((params, self.parse_expr()?))
    }
}

/// Whether tla-rs implements an operator of a standard module with the key `key`.
fn is_implemented(key: &str) -> bool {
    infix_symbol(key).is_some() || super::builtin_arity(key).is_some()
}

/// Which of `units`, the text of a module named like the standard module `known`, are units of it
/// and mean the same: each name in them that no binder in them binds is that of a standard
/// operator, neither defined in another way nor among the `imported` ones, or of a helper that the
/// module defines before as the standard one does. `imported` also has the
/// [`replaced_module_key`] of the modules that are not those the standard text means.
fn standard_units(
    known: &StandardText,
    parser: &Parser,
    units: &[Unit],
    imported: &BTreeSet<Arc<str>>,
) -> Vec<bool> {
    let mut writers: BTreeMap<&Arc<str>, Vec<usize>> = BTreeMap::new();
    for (at, unit) in units.iter().enumerate() {
        for name in &unit.names {
            writers.entry(name).or_default().push(at);
        }
    }
    let reader = UnitReader::of(parser);
    let known_unit = |unit: &Unit| {
        let written = &parser.tokens[unit.tokens.clone()];
        let is_replaced = |module: &Arc<str>| imported.contains(&replaced_module_key(module));
        let means_another =
            unit.defines.is_some() && imported_modules(written).iter().any(is_replaced);
        match means_another {
            true => None,
            false => known.unit(&reader.content(unit, written)),
        }
    };
    let read_as: Vec<Option<&KnownUnit>> = units.iter().map(known_unit).collect();
    let mut is_standard: Vec<bool> = read_as.iter().map(Option::is_some).collect();
    loop {
        let has_meaning = |at: usize, name: &Arc<str>| {
            let is_before =
                |writer: &usize| *writer == at || (*writer < at && is_standard[*writer]);
            is_native_symbol(name)
                || !imported.contains(name)
                    && match writers.get(name) {
                        Some(writers) => writers.iter().all(is_before),
                        None => !known.helpers.contains(name),
                    }
        };
        let kept: Vec<bool> = read_as
            .iter()
            .enumerate()
            .map(|(at, unit)| {
                is_standard[at]
                    && unit.is_some_and(|unit| unit.used.iter().all(|name| has_meaning(at, name)))
            })
            .collect();
        if kept == is_standard {
            return kept;
        }
        is_standard = kept;
    }
}

type Imports = BTreeSet<Arc<str>>;

/// The modules that `source` imports when it is the standard module `module`, of any release or of
/// the book "Specifying Systems", up to bound names and parentheses, or a module of
/// [`BOOK_SOURCES`]; `None` when it is another text.
///
/// A run asks several times about the same file, so the last text of each module is kept.
pub(crate) fn standard_text_imports(module: &str, source: &str) -> Option<Imports> {
    thread_local! {
        static LAST: RefCell<BTreeMap<&'static str, (String, Option<Imports>)>> =
            const { RefCell::new(BTreeMap::new()) };
    }
    let (name, _) = STANDARD_SOURCES
        .iter()
        .chain(&BOOK_SOURCES)
        .find(|(name, _)| *name == module)?;
    let known = LAST.with_borrow(|last| {
        let (text, imports) = last.get(name)?;
        (text == source).then(|| imports.clone())
    });
    known.unwrap_or_else(|| {
        let imports = imports_if_standard(module, source);
        LAST.with_borrow_mut(|last| last.insert(name, (source.into(), imports.clone())));
        imports
    })
}

fn imports_if_standard(module: &str, source: &str) -> Option<Imports> {
    let parser = Parser::new(source).ok()?;
    let written = units(&parser.tokens);
    let imports = || {
        let mut modules = BTreeSet::new();
        for unit in &written {
            modules.append(&mut imported_modules(&parser.tokens[unit.tokens.clone()]));
        }
        modules
    };
    let is_whole = parser.nested_module_bounds.is_empty()
        && written.first().is_some_and(|unit| unit.tokens.start == 0);
    if !is_whole {
        return None;
    }
    if let Some((_, text)) = BOOK_SOURCES.iter().find(|(name, _)| *name == module) {
        let known = Parser::new(text).ok()?;
        return (contents(&known, &units(&known.tokens)) == contents(&parser, &written))
            .then(imports);
    }
    let known = StandardText::of(module)?;
    let reader = UnitReader::of(&parser);
    let is_written = |import: &Content| {
        let mut statements = written.iter().filter(|unit| unit.defines.is_none());
        statements.any(|unit| reader.content(unit, &parser.tokens[unit.tokens.clone()]) == *import)
    };
    let defined: BTreeSet<&Arc<str>> = written.iter().filter_map(|u| u.defines.as_ref()).collect();
    let is_standard = known.imports.iter().all(is_written)
        && known.operators.iter().all(|key| defined.contains(key))
        && standard_units(known, &parser, &written, &BTreeSet::new())
            .into_iter()
            .all(|is_standard| is_standard);
    is_standard.then(imports)
}

fn contents(parser: &Parser, units: &[Unit]) -> Vec<Content> {
    let reader = UnitReader::of(parser);
    units
        .iter()
        .map(|unit| reader.content(unit, &parser.tokens[unit.tokens.clone()]))
        .collect()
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

/// The [`NativeDefinitions`] of the module `module` that `parser` is at the start of, as
/// [`standard_units`] tells with `imported`.
pub(super) fn native_definitions(
    module: &str,
    parser: &Parser,
    imported: &BTreeSet<Arc<str>>,
) -> NativeDefinitions {
    let mut native = NativeDefinitions::default();
    let Some(known) = StandardText::of(module) else {
        return native;
    };
    let tokens = &parser.tokens;
    let nested = super::standard_names::module_ranges(&parser.nested_module_bounds);
    let (inner, units): (Vec<Unit>, Vec<Unit>) = units(tokens).into_iter().partition(|unit| {
        let start = tokens[unit.tokens.start].span.start;
        nested.iter().any(|range| range.contains(&start))
    });
    let is_standard = standard_units(known, parser, &units, imported);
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
/// which [`is_native_symbol`].
fn is_fixed_symbol(module: &str, key: &Arc<str>) -> bool {
    let is_defined_in = |writer: &str| {
        gives(module, writer, key)
            && StandardText::of(writer).is_some_and(|text| text.operators.contains(key))
    };
    is_native_symbol(key)
        && STANDARD_SOURCES
            .iter()
            .any(|(writer, _)| is_defined_in(writer))
}

/// Whether tla-rs reads the symbol with the key `key` as the native operator in every module.
fn is_native_symbol(key: &str) -> bool {
    infix_symbol(key).is_some_and(|symbol| !REDEFINABLE_INFIX_SYMBOLS.contains(&symbol))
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

#[cfg(test)]
mod tests {
    use super::*;

    const BOOK_MODULES: [(&str, &str); 2] = [EARLIER_DEFINITIONS[1], EARLIER_DEFINITIONS[2]];

    /// Each whole text that tla-rs knows, with the name of its module.
    fn texts() -> Vec<(&'static str, String)> {
        let sources = STANDARD_SOURCES.iter().chain(&BOOK_MODULES);
        let mut texts: Vec<(&str, String)> = sources
            .chain(&BOOK_SOURCES)
            .map(|(module, text)| (*module, (*text).to_string()))
            .collect();
        for (module, text) in EARLIER_DEFINITIONS {
            if let Some((_, current)) = STANDARD_SOURCES.iter().find(|(name, _)| *name == module)
                && !text.starts_with("----")
            {
                let kept = current.lines().filter(|line| {
                    let is_replaced = |new: &str| {
                        let head = |line: &str| line.split("==").next().map(|h| h.replace(' ', ""));
                        head(new) == head(line)
                    };
                    !text.lines().any(is_replaced) && *line != "===="
                });
                let kept: Vec<&str> = kept.chain(text.lines()).chain(["===="]).collect();
                texts.push((module, kept.join("\n")));
            } else if module == "Bags" {
                texts.push((module, text.to_string()));
            }
        }
        texts
    }

    /// `text` with each of its tokens written as `write` gives it from its place, and the space
    /// between them as `space` does.
    fn rewritten(
        text: &str,
        write: impl Fn(&[Spanned<Token>], usize, &str) -> String,
        space: impl Fn(&str) -> String,
    ) -> String {
        let tokens = Parser::new(text).unwrap().tokens;
        let mut new = String::new();
        let mut end = 0;
        for (at, token) in tokens.iter().enumerate() {
            let (from, to) = (token.span.start as usize, token.span.end as usize);
            if token.value == Token::Eof {
                break;
            }
            new.push_str(&space(&text[end..from]));
            new.push_str(&write(&tokens, at, &text[from..to]));
            end = to;
        }
        new + &text[end..]
    }

    fn unchanged(space: &str) -> String {
        space.to_string()
    }

    /// Whether the name at `at` is one that a definition around it binds.
    fn is_bound_name(tokens: &[Spanned<Token>], at: usize) -> bool {
        let Token::Ident(name) = &tokens[at].value else {
            return false;
        };
        let value = |at: usize| tokens.get(at).map(|token| &token.value);
        let before = at.checked_sub(1).and_then(value);
        let is_field = before == Some(&Token::Dot)
            && at.checked_sub(2).and_then(value) != Some(&Token::Minus)
            || matches!(before, Some(Token::LBracket | Token::Comma))
                && value(at + 1) == Some(&Token::Colon);
        let is_defined = units(tokens)
            .iter()
            .any(|unit| unit.names.contains(name) || imports(tokens, unit).contains(name));
        let is_of_instance = before == Some(&Token::Bang);
        !is_field && !is_of_instance && !is_defined && name.as_ref() != "STRING"
    }

    fn imports(tokens: &[Spanned<Token>], unit: &Unit) -> BTreeSet<Arc<str>> {
        imported_modules(&tokens[unit.tokens.clone()])
    }

    /// Whether the name or number at `at` can stand in parentheses.
    fn is_operand(tokens: &[Spanned<Token>], at: usize) -> bool {
        let value = |at: usize| tokens.get(at).map(|token| &token.value);
        let is_atom = matches!(value(at), Some(Token::Int(_))) || is_bound_name(tokens, at);
        let ends = matches!(
            value(at + 1),
            Some(
                Token::RParen
                    | Token::RBrace
                    | Token::Plus
                    | Token::Eq
                    | Token::Neq
                    | Token::Then
                    | Token::Else
                    | Token::Union
                    | Token::DotDot
            )
        );
        let parameters = |unit: &Unit| {
            let from = unit.tokens.start;
            let equals = |token: &Spanned<Token>| token.value == Token::EqEq;
            from..from
                + tokens[unit.tokens.clone()]
                    .iter()
                    .position(equals)
                    .unwrap_or(0)
        };
        let starts = at
            .checked_sub(1)
            .and_then(value)
            .is_some_and(|before| !matches!(before, Token::Dot | Token::Comma | Token::LParen));
        is_atom
            && starts
            && ends
            && !units(tokens)
                .iter()
                .any(|unit| parameters(unit).contains(&at))
    }

    /// The definitions of `text`, or the whole of it, that are not those of the standard module
    /// `module`.
    fn others(module: &str, how: &str, text: &str) -> Option<String> {
        if standard_text_imports(module, text).is_some() {
            return None;
        }
        let parser = Parser::new(text).unwrap();
        let units = units(&parser.tokens);
        let changed: Vec<Arc<str>> = StandardText::of(module)
            .map(|known| standard_units(known, &parser, &units, &BTreeSet::new()))
            .unwrap_or_default()
            .into_iter()
            .zip(&units)
            .filter(|(is_standard, _)| !is_standard)
            .filter_map(|(_, unit)| unit.defines.clone())
            .collect();
        Some(format!("{module}, {how}: {changed:?}\n{text}"))
    }

    #[test]
    fn a_text_is_the_standard_one_whatever_its_bound_names_parentheses_and_spaces() {
        type Write = fn(&[Spanned<Token>], usize, &str) -> String;
        let same: Write = |_, _, text| text.to_string();
        let renamed: Write = |tokens, at, text| match is_bound_name(tokens, at) {
            true => format!("{text}_new"),
            false => text.to_string(),
        };
        let one_letter: Write = |tokens, at, text| match is_bound_name(tokens, at) {
            true => {
                let names: BTreeSet<Arc<str>> = (0..tokens.len())
                    .filter(|at| is_bound_name(tokens, *at))
                    .filter_map(|at| name(&tokens[at].value))
                    .collect();
                let place = names.iter().rev().position(|name| **name == *text);
                format!("n{}", place.unwrap())
            }
            false => text.to_string(),
        };
        let in_parentheses: Write = |tokens, at, text| match is_operand(tokens, at) {
            true => format!("((  {text}))"),
            false => text.to_string(),
        };
        let spelled: Write = |_, _, text| {
            let spellings = [
                ("\\o", "\\circ"),
                ("(+)", "\\oplus"),
                ("(-)", "\\ominus"),
                ("\\leq", "=<"),
                ("\\geq", ">="),
                ("\\cup", "\\union"),
                ("\\in", "∈"),
                ("#", "/="),
                ("\\/", "\\lor"),
            ];
            let other = spellings.iter().find(|(written, _)| *written == text);
            other.map_or(text, |(_, other)| other).to_string()
        };
        let mut wrong: Vec<String> = Vec::new();
        for (module, text) in texts() {
            let ways: [(&str, Write); 5] = [
                ("as it is", same),
                ("names", renamed),
                ("other names", one_letter),
                ("parentheses", in_parentheses),
                ("spellings", spelled),
            ];
            let is_user_module = BOOK_SOURCES.iter().any(|(name, _)| *name == module);
            let read_ways = if is_user_module { 1 } else { ways.len() };
            for (how, write) in ways.into_iter().take(read_ways) {
                wrong.extend(others(module, how, &rewritten(&text, write, unchanged)));
            }
            let bodies = rewritten(
                &text,
                |tokens, at, text| {
                    let ends_unit = units(tokens).iter().any(|unit| {
                        unit.tokens.end == at + 1
                            && unit.defines.is_some()
                            && imports(tokens, unit).is_empty()
                    });
                    let opens = tokens[at].value == Token::EqEq
                        && units(tokens).iter().any(|unit| {
                            let written = &tokens[unit.tokens.clone()];
                            let first = written.iter().position(|token| token.value == Token::EqEq);
                            first.map(|first| unit.tokens.start + first) == Some(at)
                                && unit.defines.is_some()
                                && imports(tokens, unit).is_empty()
                        });
                    match (opens, ends_unit) {
                        (true, _) => format!("{text}("),
                        (_, true) => format!("{text})"),
                        _ => text.to_string(),
                    }
                },
                unchanged,
            );
            if !is_user_module {
                wrong.extend(others(module, "parentheses around bodies", &bodies));
            }
            let spread = |space: &str| match space {
                "" => " ".to_string(),
                space => space.replace(' ', "  "),
            };
            wrong.extend(others(module, "spaces", &rewritten(&text, same, spread)));
            let comments = |space: &str| match space.contains('\n') {
                true => space.replacen('\n', " \\* comment\n(* another *)\n", 1),
                false => space.to_string(),
            };
            wrong.extend(others(
                module,
                "comments",
                &rewritten(&text, same, comments),
            ));
            wrong.extend(others(module, "line ends", &text.replace('\n', "\r\n")));
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }

    /// Each definition with one use of a name replaced by another bound name of the definition, or
    /// one operator by another. Only a bound name that nothing uses can be any other.
    #[test]
    fn a_text_with_another_name_or_operator_is_another_one() {
        let mut same = BTreeSet::new();
        for (module, text) in texts() {
            let tokens = Parser::new(&text).unwrap().tokens;
            for unit in units(&tokens) {
                let names: BTreeSet<Arc<str>> = unit
                    .tokens
                    .clone()
                    .filter(|at| is_bound_name(&tokens, *at))
                    .filter_map(|at| name(&tokens[at].value))
                    .collect();
                for at in unit.tokens.clone().skip(1) {
                    let written = name(&tokens[at].value);
                    let others: Vec<String> = match &tokens[at].value {
                        Token::Ident(_) if is_bound_name(&tokens, at) => names
                            .iter()
                            .filter(|name| Some(*name) != written.as_ref())
                            .map(ToString::to_string)
                            .collect(),
                        Token::Plus => vec!["-".into()],
                        Token::Minus => vec!["+".into()],
                        Token::Union => vec!["\\cap".into()],
                        Token::Int(number) => vec![(number + 1).to_string()],
                        Token::Le => vec!["<".into()],
                        Token::Gt => vec!["\\geq".into()],
                        _ => Vec::new(),
                    };
                    for other in others {
                        let span = tokens[at].span;
                        let changed = format!(
                            "{}{other}{}",
                            &text[..span.start as usize],
                            &text[span.end as usize..]
                        );
                        if standard_text_imports(module, &changed).is_some() {
                            let defined = unit.defines.clone().unwrap_or_default();
                            same.insert((defined.to_string(), written.clone()));
                        }
                    }
                }
            }
        }
        let unused = [
            ("Assert", "out"),
            ("Assert", "v"),
            ("RandomElement", "x"),
            ("SetToBag", "e"),
            ("SubBag", "x"),
            ("Sum", "e"),
            ("TLCGet", "i"),
            ("TLCGet", "n"),
            ("TLCSet", "i"),
            ("TLCSet", "v"),
            ("ToString", "x"),
            ("\\*", "b"),
            ("\\:>", "x"),
        ];
        let unused = unused.map(|(defined, name)| (defined.to_string(), Some(name.into())));
        assert_eq!(same, BTreeSet::from(unused));
    }
}
