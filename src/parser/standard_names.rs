//! Which names of the standard modules' operators a module gives a meaning of its own. The lexer
//! reads each such name (`Len`, `Cardinality`, `TLCGet`, ...) as a keyword of its own.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::lexer::{NestedModuleBound, Token, builtin_operator};
use crate::span::Spanned;

/// The names that a nested module has from the modules it extends and not from those around it,
/// with whether they are standard operators.
pub(super) type ExtendedNames = BTreeMap<Arc<str>, bool>;

/// Makes the name of a standard operator an identifier where no other reading is possible:
/// `I!Len`, whatever `I` is an instance of, `WITH Len <- e`, and as the name of a module. Returns
/// the names used in the first way.
pub(super) fn name_qualified(tokens: &mut [Spanned<Token>]) -> BTreeSet<Arc<str>> {
    let mut qualified = BTreeSet::new();
    for at in 0..tokens.len() {
        let is_qualified = at > 0 && tokens[at - 1].value == Token::Bang;
        let is_substituted = tokens
            .get(at + 1)
            .is_some_and(|after| after.value == Token::LeftArrow);
        if is_qualified && let Some((name, _)) = builtin_operator(&tokens[at].value) {
            qualified.insert(name.into());
        }
        if is_qualified || is_substituted || names_module(tokens, at) || is_label(tokens, at) {
            name_token(&mut tokens[at].value);
        }
    }
    qualified
}

/// Whether the name at `at` is a label, `Len :: e` or `Len(i) :: e`.
fn is_label(tokens: &[Spanned<Token>], at: usize) -> bool {
    is_name(&tokens[at].value) && *value_at(tokens, after_group(tokens, at + 1)) == Token::LabelSep
}

/// Whether the standard operator's name at `at` is that of a module, in its header or where it is
/// imported.
fn names_module(tokens: &[Spanned<Token>], at: usize) -> bool {
    if builtin_operator(&tokens[at].value).is_none() {
        return false;
    }
    let before = &tokens[..at];
    match before.last().map(|token| &token.value) {
        Some(Token::Module | Token::Instance | Token::Extends) => true,
        Some(Token::Comma) => {
            let mut listed = before.iter().rev();
            listed
                .find(|token| !(token.value == Token::Comma || is_name(&token.value)))
                .is_some_and(|token| token.value == Token::Extends)
        }
        _ => false,
    }
}

/// Makes the name of a standard operator an identifier in each module of `tokens` that defines,
/// declares or binds it, or sees it so from around it, and everywhere if it is among the
/// `imported`, which other modules define, but in a nested module that extends the standard one.
/// SANY refuses to give a name another meaning where the
/// standard operator is visible, so such a module does not use that one, except after an unnamed
/// `INSTANCE`, which can bring it in, below a definition with a parameter or bound variable of the
/// name. A nested module does not see one from around it if it is among its `extended` names.
/// Returns the names that became identifiers.
pub(super) fn name_own(
    tokens: &mut [Spanned<Token>],
    bounds: &[NestedModuleBound],
    imported: &BTreeSet<Arc<str>>,
    extended: &BTreeMap<Arc<str>, ExtendedNames>,
) -> BTreeSet<Arc<str>> {
    let own = OwnNames::of(tokens);
    let instanced = unnamed_instances(tokens);
    let modules = module_ranges(bounds);
    let extending = extending_ranges(bounds, extended);
    let is_extended_between = |name: &str, from: u32, to: u32| {
        extending.iter().any(|(range, names)| {
            range.contains(&to) && !range.contains(&from) && names.contains_key(name)
        })
    };
    let innermost = |offset: u32| {
        let around = modules.iter().filter(|range| range.contains(&offset));
        around.min_by_key(|range| range.end - range.start)
    };
    let is_instanced_between = |from: u32, to: u32| {
        instanced
            .iter()
            .any(|at| (from..to).contains(at) && innermost(*at) == innermost(to))
    };
    let is_own = |name: &'static str, offset: u32| {
        let is_here = |at: u32| innermost(at) == innermost(offset);
        let in_module = own
            .of_module
            .iter()
            .any(|(other, at)| *other == name && is_here(*at))
            || own.anywhere.iter().any(|(other, at)| {
                *other == name && is_here(*at) && !is_instanced_between(*at, offset)
            });
        let around = || {
            own.of_module.iter().any(|(other, at)| {
                let is_seen = modules
                    .iter()
                    .filter(|range| range.contains(&offset) && !range.contains(at))
                    .all(|range| *at < range.start);
                *other == name
                    && is_seen
                    && !is_extended_between(name, *at, offset)
                    && innermost(*at).is_none_or(|range| range.contains(&offset))
            })
        };
        let is_standard = || {
            extending
                .iter()
                .filter(|(range, _)| range.contains(&offset))
                .filter_map(|(range, names)| Some((range.end - range.start, names.get(name)?)))
                .min_by_key(|(length, _)| *length)
                .is_some_and(|(_, is_standard)| *is_standard)
        };
        in_module || around() || (imported.contains(name) && !is_standard())
    };
    let mut named = BTreeSet::new();
    for token in tokens {
        if let Some((name, _)) = builtin_operator(&token.value)
            && is_own(name, token.span.start)
        {
            name_token(&mut token.value);
            named.insert(name.into());
        }
    }
    named
}

/// `Nat` and `Int`, if the module around all nested ones uses them as the standard sets.
pub(super) fn used_sets(
    tokens: &[Spanned<Token>],
    bounds: &[NestedModuleBound],
) -> Vec<&'static str> {
    let nested = module_ranges(bounds);
    let is_used = |set: &Token| {
        tokens.iter().any(|token| {
            token.value == *set && !nested.iter().any(|range| range.contains(&token.span.start))
        })
    };
    [Token::Nat, Token::Integers]
        .iter()
        .filter(|set| is_used(set))
        .filter_map(|set| builtin_operator(set).map(|(name, _)| name))
        .collect()
}

/// The offset of each `INSTANCE` without a name.
fn unnamed_instances(tokens: &[Spanned<Token>]) -> Vec<u32> {
    tokens
        .iter()
        .enumerate()
        .filter(|(at, token)| {
            token.value == Token::Instance && (*at == 0 || tokens[at - 1].value != Token::EqEq)
        })
        .map(|(_, token)| token.span.start)
        .collect()
}

fn name_token(token: &mut Token) {
    if let Some((name, _)) = builtin_operator(token) {
        *token = Token::Ident(crate::intern::intern(name));
    }
}

/// Where each nested module is, by the offsets of its header and its end.
fn module_ranges(bounds: &[NestedModuleBound]) -> Vec<std::ops::Range<u32>> {
    let mut open = Vec::new();
    let mut ranges = Vec::new();
    for bound in bounds {
        match bound {
            NestedModuleBound::Open(_, start) => open.push(*start),
            NestedModuleBound::Close(end) => ranges.extend(open.pop().map(|start| start..*end)),
        }
    }
    ranges.extend(open.into_iter().map(|start| start..u32::MAX));
    ranges
}

/// Where each nested module with `extended` names is, and these names. The path of a module
/// starts with the name of the outermost one, which `bounds` do not tell.
fn extending_ranges<'a>(
    bounds: &[NestedModuleBound],
    extended: &'a BTreeMap<Arc<str>, ExtendedNames>,
) -> Vec<(std::ops::Range<u32>, &'a ExtendedNames)> {
    let names_of = |open: &[(&str, u32)]| {
        let path: Vec<&str> = open.iter().map(|(name, _)| *name).collect();
        let path = path.join("!");
        extended
            .iter()
            .find(|(known, _)| known.split_once('!').is_some_and(|(_, rest)| rest == path))
            .map(|(_, names)| names)
    };
    let mut open: Vec<(&str, u32)> = Vec::new();
    let mut ranges = Vec::new();
    for bound in bounds {
        match bound {
            NestedModuleBound::Open(name, start) => open.push((name, *start)),
            NestedModuleBound::Close(end) => {
                let names = names_of(&open);
                if let Some((_, start)) = open.pop() {
                    ranges.extend(names.map(|names| (start..*end, names)));
                }
            }
        }
    }
    ranges
}

/// The names of standard operators that the tokens give another meaning, each with an offset
/// where they do.
#[derive(Default)]
struct OwnNames {
    /// What a module declares or defines, which the modules nested in it see.
    of_module: Vec<(&'static str, u32)>,
    /// These, and the names of parameters, bound variables and `LET` definitions.
    anywhere: Vec<(&'static str, u32)>,
}

impl OwnNames {
    fn of(tokens: &[Spanned<Token>]) -> Self {
        let mut own = Self::default();
        let mut open_lets = 0usize;
        for (at, token) in tokens.iter().enumerate() {
            match &token.value {
                Token::Let => open_lets += 1,
                Token::Def => open_lets = open_lets.saturating_sub(1),
                Token::Variables | Token::Constants | Token::Recursive => {
                    let declared = declared_names(tokens, at + 1);
                    own.add(tokens, declared, open_lets == 0);
                }
                Token::Exists | Token::Forall | Token::Choose | Token::Lambda => {
                    own.add(tokens, bound_names(tokens, at + 1), false);
                }
                Token::New => own.add(tokens, assumed_name(tokens, at), false),
                Token::By => {
                    let taken = bound_names(tokens, at + 1);
                    let is_take = taken
                        .last()
                        .is_some_and(|last| *value_at(tokens, last + 1) == Token::In);
                    own.add(tokens, taken.into_iter().filter(|_| is_take), false);
                }
                Token::LBracket if opens_function(tokens, at) => {
                    own.add(tokens, bound_names(tokens, at + 1), false);
                }
                Token::LBrace => own.add(tokens, bound_by_set(tokens, at), false),
                _ => {}
            }
            if let Some(parameters) = defined_at(tokens, at) {
                own.add(
                    tokens,
                    [at],
                    open_lets == 0 && !is_right_parameter(tokens, at),
                );
                own.add(tokens, parameters, false);
            }
            if is_bound_in_set(tokens, at) || is_left_parameter(tokens, at) {
                own.add(tokens, [at], false);
            }
        }
        own
    }

    fn add(
        &mut self,
        tokens: &[Spanned<Token>],
        places: impl IntoIterator<Item = usize>,
        is_of_module: bool,
    ) {
        for token in places.into_iter().filter_map(|at| tokens.get(at)) {
            if let Some((name, _)) = builtin_operator(&token.value) {
                self.anywhere.push((name, token.span.start));
                if is_of_module {
                    self.of_module.push((name, token.span.start));
                }
            }
        }
    }
}

fn is_name(token: &Token) -> bool {
    matches!(token, Token::Ident(_)) || builtin_operator(token).is_some()
}

fn value_at(tokens: &[Spanned<Token>], at: usize) -> &Token {
    tokens.get(at).map_or(&Token::Eof, |token| &token.value)
}

/// The place after the group in parentheses or brackets that opens at `open`, or `open` itself
/// if none does.
pub(super) fn after_group(tokens: &[Spanned<Token>], open: usize) -> usize {
    let (opening, closing) = match value_at(tokens, open) {
        Token::LParen => (Token::LParen, Token::RParen),
        Token::LBracket => (Token::LBracket, Token::RBracket),
        _ => return open,
    };
    let mut depth = 0usize;
    for (at, token) in tokens.iter().enumerate().skip(open) {
        if token.value == opening {
            depth += 1;
        } else if token.value == closing {
            depth -= 1;
            if depth == 0 {
                return at + 1;
            }
        }
    }
    tokens.len()
}

/// The places of the parameters if the name at `at` is the one defined by `Op == e`,
/// `Op(p, q) == e` or `f[x \in S] == e`.
fn defined_at(tokens: &[Spanned<Token>], at: usize) -> Option<Vec<usize>> {
    let opening = value_at(tokens, at + 1);
    let may_be_defined = is_name(value_at(tokens, at))
        && matches!(opening, Token::EqEq | Token::LParen | Token::LBracket);
    let end = may_be_defined.then(|| after_group(tokens, at + 1))?;
    let is_defined = *value_at(tokens, end) == Token::EqEq;
    is_defined.then(|| match opening {
        Token::LParen => (at + 1..end).collect(),
        Token::LBracket => bound_names(tokens, at + 2),
        _ => Vec::new(),
    })
}

/// The tokens from `from` on, each with its place, up to the end of the group or definition they
/// are in, leaving out those in a group or a `LET` and the colon of each quantifier, `CHOOSE` or
/// `LAMBDA`.
fn outside_groups(tokens: &[Spanned<Token>], from: usize) -> impl Iterator<Item = (usize, &Token)> {
    let mut depth = 0usize;
    let mut open_binders = 0usize;
    tokens
        .iter()
        .enumerate()
        .skip(from)
        .map_while(move |(place, token)| {
            match token.value {
                Token::LParen | Token::LBrace | Token::LBracket | Token::LAngle | Token::Let => {
                    depth += 1;
                }
                Token::RParen | Token::RBrace | Token::RBracket | Token::RAngle | Token::Def => {
                    depth = depth.checked_sub(1)?;
                }
                _ if depth > 0 => {}
                Token::EqEq => return None,
                Token::Exists | Token::Forall | Token::Choose | Token::Lambda => open_binders += 1,
                Token::Colon if open_binders > 0 => open_binders -= 1,
                _ => return Some(Some((place, &token.value))),
            }
            Some(None)
        })
        .flatten()
}

/// The places of the names that the set whose brace is at `at` binds: `x` in `{x \in S : P}` and
/// in `{e : x \in S}`.
fn bound_by_set(tokens: &[Spanned<Token>], at: usize) -> Vec<usize> {
    let colon = outside_groups(tokens, at + 1).find(|(_, token)| **token == Token::Colon);
    let Some((colon, _)) = colon else {
        return Vec::new();
    };
    let first = bound_names(tokens, at + 1);
    let is_filter = first
        .last()
        .is_some_and(|last| *value_at(tokens, last + 1) == Token::In);
    match is_filter {
        true => first,
        false => bound_names(tokens, colon + 1),
    }
}

/// Whether the bracket at `at` opens a function, `[x, y \in S |-> e]`.
fn opens_function(tokens: &[Spanned<Token>], at: usize) -> bool {
    outside_groups(tokens, at + 1)
        .take_while(|(_, token)| **token != Token::MapsTo)
        .any(|(_, token)| *token == Token::In)
        && outside_groups(tokens, at + 1).any(|(_, token)| *token == Token::MapsTo)
}

/// The places of the names that a declaration lists from `at` on, `Op(_, _)` and `_ ++ _` among
/// them.
fn declared_names(tokens: &[Spanned<Token>], mut at: usize) -> Vec<usize> {
    let mut names = Vec::new();
    loop {
        at = match value_at(tokens, at) {
            Token::Underscore => at + 3,
            name if is_name(name) => {
                names.push(at);
                after_group(tokens, at + 1)
            }
            _ => return names,
        };
        if *value_at(tokens, at) != Token::Comma {
            return names;
        }
        at += 1;
    }
}

/// The place of the name that the `NEW` at `at` declares, after the kind it may give, as in
/// `NEW STATE p`.
fn assumed_name(tokens: &[Spanned<Token>], at: usize) -> Option<usize> {
    let is_kind = matches!(
        value_at(tokens, at + 1),
        Token::Constants | Token::Variables
    ) || matches!(value_at(tokens, at + 1), Token::Ident(kind) if matches!(&**kind, "STATE" | "ACTION" | "TEMPORAL"));
    let place = at + 1 + usize::from(is_kind);
    is_name(value_at(tokens, place)).then_some(place)
}

/// The places of the names that a quantifier, `CHOOSE` or `LAMBDA` binds from `at` on, up to its
/// colon.
fn bound_names(tokens: &[Spanned<Token>], mut at: usize) -> Vec<usize> {
    let mut names = Vec::new();
    loop {
        while is_name(value_at(tokens, at))
            || matches!(
                value_at(tokens, at),
                Token::Comma | Token::LAngle | Token::RAngle
            )
        {
            names.push(at);
            at += 1;
        }
        let next = (*value_at(tokens, at) == Token::In).then(|| next_bound(tokens, at + 1));
        match next.flatten() {
            Some(next) => at = next,
            None => return names,
        }
    }
}

/// The place after the comma that ends the set at `at`, if another bound follows it.
fn next_bound(tokens: &[Spanned<Token>], at: usize) -> Option<usize> {
    let (end, token) = outside_groups(tokens, at)
        .find(|(_, token)| matches!(token, Token::Comma | Token::Colon | Token::MapsTo))?;
    (*token == Token::Comma).then_some(end + 1)
}

/// Whether the name at `at` is the left parameter in the definition of an infix operator,
/// `p ++ q == e`.
fn is_left_parameter(tokens: &[Spanned<Token>], at: usize) -> bool {
    super::Parser::infix_op_name(value_at(tokens, at + 1)).is_some()
        && is_name(value_at(tokens, at + 2))
        && *value_at(tokens, at + 3) == Token::EqEq
}

/// Whether the name at `at`, which comes before a `==`, is the right parameter in the definition
/// of an infix operator, `p ++ q == e`.
fn is_right_parameter(tokens: &[Spanned<Token>], at: usize) -> bool {
    at.checked_sub(1)
        .is_some_and(|before| super::Parser::infix_op_name(&tokens[before].value).is_some())
}

/// Whether the name at `at` is an operator with parameters before a `\in`: it is no element, so
/// it is a bound name there, as in `{Len \in S : P}`.
fn is_bound_in_set(tokens: &[Spanned<Token>], at: usize) -> bool {
    builtin_operator(value_at(tokens, at)).is_some_and(|(_, arity)| arity > 0)
        && *value_at(tokens, at + 1) == Token::In
}
