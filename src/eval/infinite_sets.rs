//! Sets and functions built from an infinite set.
//!
//! `Nat`, `Int` and their combinations with finite sets are exact
//! ([`IntegerSet`]); any other set built from an infinite one is a [`LazySet`],
//! which holds its parts, and a function over such a set is a [`LazyFunction`].
//! The functions here answer a question about them from the parts: exactly, or
//! with an error naming the infinite set when only its elements could tell.
//! [`elements`] is the one place that lists elements. A quantifier, `CHOOSE` or an
//! assignment needs all of them ([`Listing::Every`]), which is an error when there are
//! infinitely many. A question may be settled by some of them
//! (`5 \in {n + 1 : n \in Nat}`), as one that is there or differs is a proof, while its
//! absence proves nothing ([`Listing::Witnesses`]).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::Definitions;
use super::ast_utils::{expr_references, names_read};
use super::combinatorics::{AllowedSizes, allowed_sizes, subset_count, subsets_of_sizes};
use super::compare::{
    MembersKind, every_part_contained, is_untyped_model, misses_are_comparable, not_a_member_kind,
    set_contains, value_contains, values_equal,
};
use super::core::eval;
use super::error::{EvalError, Result};
use super::helpers::{
    MembershipOf, cartesian_product_records, combine, fn_as_tuple, is_membership_error,
};
use super::set_facts;
use crate::ast::{AsFunction, Env, Expr, State, Value};
use crate::checker::format_value;
use crate::integer_set::IntegerSet;
use crate::lazy_value::{
    Closure, LazyFunction, LazySet, has_an_element, is_infinite_set, lazy_part, noted_by,
    one_level, unlisted_part, without_noting,
};

/// The most functions `[S -> T]` lists: a set of more would take the memory of the
/// machine, and is held by its parts like an infinite one.
const MAX_LISTED_FUNCTIONS: usize = 1 << 24;

/// About how many elements a set lists as witnesses at most.
const MAX_WITNESSES: usize = 20_000;

/// The integers of an infinite set that are listed as witnesses are those within this
/// distance of 0.
const WITNESS_BOUND: i64 = 100;

/// What the elements of a set are listed for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Listing {
    /// To visit each of them, an error for an infinite set.
    Every,
    /// To find an element that settles a question by being there: some may be missing.
    Witnesses,
}

/// Whether `value` is a set that is not a list of elements.
pub(crate) fn is_infinite(value: &Value) -> bool {
    matches!(
        value,
        Value::IntSet(_) | Value::InfiniteSet(_) | Value::LazySet(_)
    )
}

/// Whether `value` is or holds, at any depth, a set or function that is not a list of elements.
pub(crate) fn holds_infinite(value: &Value) -> bool {
    match value {
        Value::Set(elements) => elements.iter().any(holds_infinite),
        Value::Tuple(elements) => elements.iter().any(holds_infinite),
        Value::Record(fields) => fields.values().any(holds_infinite),
        Value::Fn(map) => map
            .iter()
            .any(|(key, value)| holds_infinite(key) || holds_infinite(value)),
        Value::LazyFn(_) => true,
        _ => is_infinite(value),
    }
}

fn is_set(value: &Value) -> bool {
    matches!(value, Value::Set(_)) || is_infinite(value)
}

pub(crate) fn is_empty(value: &Value) -> bool {
    matches!(value, Value::Set(elements) if elements.is_empty())
}

/// The error for `question`, which only every element of `unlisted`, a set as
/// [`unlisted_part`] names it, could answer.
pub(crate) fn undecided(question: &str, unlisted: &str) -> EvalError {
    EvalError::Undecided {
        message: format!("cannot decide {question}: that needs every element of {unlisted}"),
        span: None,
    }
}

fn undecided_about(question: &str, values: &[&Value]) -> EvalError {
    let unlisted = values.iter().find_map(|value| unlisted_part(value));
    undecided(question, &unlisted.unwrap_or_default())
}

/// The error for enumerating `set`.
pub(crate) fn not_enumerable(set: &Value) -> EvalError {
    let unlisted = unlisted_part(set).unwrap_or_default();
    let shown = format_value(set);
    EvalError::domain_error(match unlisted.contains(&shown) {
        true => format!("cannot enumerate {unlisted}"),
        false => format!("cannot enumerate {shown}, which is built from {unlisted}"),
    })
}

/// The error for a value that needs every point of the lazy function `function`.
pub(crate) fn function_not_enumerable(function: &LazyFunction) -> EvalError {
    let name = unlisted_part(&function.domain).unwrap_or_default();
    EvalError::domain_error(format!(
        "cannot enumerate the function {function}: its domain is built from {name}"
    ))
}

/// `value` as the value of `holder`, a variable or the `VIEW`: an error when it is
/// or holds a lazy set or function, as states are told apart by their values.
pub(crate) fn state_value(holder: &str, value: Value) -> Result<Value> {
    match lazy_part(&value) {
        Some(held) => Err(held_in_a_state(holder, held)),
        None => Ok(value),
    }
}

fn held_in_a_state(holder: &str, held: &Value) -> EvalError {
    let name = unlisted_part(held).unwrap_or_default();
    EvalError::domain_error(format!(
        "{holder} holds {}, built from {name}: states are compared by \
         their values, and only its elements could tell two such values apart",
        format_value(held)
    ))
}

/// The state giving each of `vars` its value.
pub(crate) fn state_of(vars: &[Arc<str>], values: Vec<Value>) -> Result<State> {
    let lazy = vars
        .iter()
        .zip(&values)
        .find_map(|(var, value)| Some((var, lazy_part(value)?)));
    match lazy {
        Some((var, held)) => Err(held_in_a_state(&format!("variable {var}"), held)),
        None => Ok(State { values }),
    }
}

/// `body` with `param` open, and what the rest of it reads in `env` and `defs`:
/// all of both when it reads names that its text does not show, as `ENABLED` or an
/// instance's operator does.
fn capture(param: &Arc<str>, body: &Expr, env: &Env, defs: &Definitions) -> Closure {
    let (env, defs) = match names_read(body, defs) {
        Some(names) => (
            names
                .iter()
                .filter(|name| *name != param)
                .filter_map(|name| Some((name.clone(), env.get(name)?.clone())))
                .collect(),
            names
                .iter()
                .filter_map(|name| Some((name.clone(), defs.get(name)?.clone())))
                .collect(),
        ),
        None => (env.clone(), defs.clone()),
    };
    let level = super::search_reads::reads_level(body, &defs).then(super::global_state::level_read);
    let trace = super::global_state::trace_position()
        .filter(|_| super::search_reads::reads_trace(body, &defs));
    Closure {
        param: param.clone(),
        body: Arc::new(body.clone()),
        env,
        defs,
        level,
        trace,
    }
}

/// `closure` applied to `values` in turn.
fn each_applied<T>(
    closure: &Closure,
    values: impl IntoIterator<Item = T>,
    argument: impl Fn(&T) -> Value,
    mut receive: impl FnMut(T, Value) -> Result<()>,
) -> Result<()> {
    let mut env = closure.env.clone();
    for value in values {
        env.insert(closure.param.clone(), argument(&value));
        let result = body_value(closure, &mut env)?;
        receive(value, result)?;
    }
    Ok(())
}

fn applied(closure: &Closure, argument: Value) -> Result<Value> {
    let mut env = closure.env.clone();
    env.insert(closure.param.clone(), argument);
    body_value(closure, &mut env)
}

/// The value of the expression of `closure` in `env`, at the level and with the `Trace` that the
/// closure was made at.
fn body_value(closure: &Closure, env: &mut Env) -> Result<Value> {
    let mut evaluate = || eval(&closure.body, env, &closure.defs);
    let mut at_level = || match closure.level {
        Some(read) => super::global_state::at_level_read(read, &mut evaluate),
        None => evaluate(),
    };
    match &closure.trace {
        Some(position) => super::global_state::at_trace_position(position, at_level),
        None => at_level(),
    }
}

fn holds(closure: &Closure, argument: Value) -> Result<bool> {
    match applied(closure, argument)? {
        Value::Bool(holds) => Ok(holds),
        other => Err(EvalError::type_mismatch("Bool", other)),
    }
}

/// `{param \in domain : predicate}` for a `domain` that is not enumerated.
pub(crate) fn filter(
    param: &Arc<str>,
    domain: Value,
    predicate: &Expr,
    env: &Env,
    defs: &Definitions,
) -> Value {
    LazySet::Filter(domain, capture(param, predicate, env, defs)).into_value()
}

/// `{element : param \in domain}` for a `domain` that is not enumerated.
pub(crate) fn image(
    param: &Arc<str>,
    domain: Value,
    element: &Expr,
    env: &Env,
    defs: &Definitions,
) -> Value {
    LazySet::Image(domain, capture(param, element, env, defs)).into_value()
}

/// `[param \in domain |-> body]` for a `domain` that is not enumerated.
pub(crate) fn function(
    param: &Arc<str>,
    domain: Value,
    body: &Expr,
    env: &Env,
    defs: &Definitions,
) -> Value {
    LazyFunction {
        domain,
        values: capture(param, body, env, defs),
        updates: BTreeMap::new(),
    }
    .into_value()
}

/// The function that is `value` everywhere on `domain`.
fn constant_function(domain: Value, value: Value) -> Value {
    let values = Closure {
        param: crate::intern::intern("x"),
        body: Arc::new(Expr::Lit(value)),
        env: Env::new(),
        defs: Definitions::new(),
        level: None,
        trace: None,
    };
    LazyFunction {
        domain,
        values,
        updates: BTreeMap::new(),
    }
    .into_value()
}

fn sets_or_error(left: &Value, right: &Value) -> Result<()> {
    match [left, right].into_iter().find(|value| !is_set(value)) {
        Some(other) => Err(EvalError::type_mismatch("Set", other.clone())),
        None => Ok(()),
    }
}

/// Both sets as sets of integers and finite sets, when one is infinite and the
/// result of an operator on them is exact.
fn exact_pair(left: &Value, right: &Value) -> Option<(IntegerSet, IntegerSet)> {
    Some((IntegerSet::of(left)?, IntegerSet::of(right)?))
}

/// [`exact_pair`] for an operator that tests the elements of one set as `\in` the
/// other: only when each member that is not an integer is a model value without a type,
/// which differs from every other value. `1 \in Nat \ {"a"}` compares `1` with `"a"`, which is found
/// only when the element is asked about.
fn exactly_tested_pair(left: &Value, right: &Value) -> Option<(IntegerSet, IntegerSet)> {
    exact_pair(left, right).filter(|(left, right)| {
        let mut others = left.others().iter().chain(right.others().iter());
        others.all(is_untyped_model)
    })
}

pub(crate) fn union(left: Value, right: Value) -> Result<Value> {
    sets_or_error(&left, &right)?;
    match (left, right) {
        (Value::Set(left), Value::Set(right)) => Ok(set_facts::union(left, right)),
        (set, empty) | (empty, set) if is_empty(&empty) => Ok(set),
        (left, right) => Ok(match exact_pair(&left, &right) {
            Some((left, right)) => left.union(&right).into_value(),
            None => match (&left, &right) {
                (Value::LazySet(lazy), Value::Set(more)) => match lazy.as_ref() {
                    LazySet::Union(whole, Value::Set(listed)) => {
                        LazySet::Union(whole.clone(), Value::set(listed.as_ref() | more.as_ref()))
                            .into_value()
                    }
                    _ => LazySet::Union(left, right).into_value(),
                },
                _ => LazySet::Union(left, right).into_value(),
            },
        }),
    }
}

/// `left \cap right`, listed when one of the sets is: the elements of `left` that are in
/// `right`, each tested as `\in` tests it.
pub(crate) fn intersection(left: Value, right: Value) -> Result<Value> {
    sets_or_error(&left, &right)?;
    match (left, right) {
        (Value::Set(left), Value::Set(right)) => {
            let (part, undecided) = noted_by(|| left.as_ref() & right.as_ref());
            if undecided.is_some() {
                return members_that_are(left, &Value::Set(right), true);
            }
            if part.len() < left.len() {
                let missed = left.iter().filter(|value| !part.contains(value));
                misses_are_comparable(&left, &right, missed, left.len() - part.len())?;
            }
            let smaller = if left.len() < right.len() {
                &left
            } else {
                &right
            };
            Ok(set_facts::subset(smaller, part))
        }
        (Value::Set(listed), other) | (other, Value::Set(listed)) => {
            members_that_are(listed, &other, true)
        }
        (left, right) => Ok(match exactly_tested_pair(&left, &right) {
            Some((left, right)) => left.intersection(&right).into_value(),
            None => LazySet::Intersection(left, right).into_value(),
        }),
    }
}

/// `left \ right`, listed when `left` is, its elements tested in the same way.
pub(crate) fn difference(left: Value, right: Value) -> Result<Value> {
    sets_or_error(&left, &right)?;
    match (left, right) {
        (Value::Set(left), Value::Set(right)) => {
            let (part, undecided) = noted_by(|| left.as_ref() - right.as_ref());
            if undecided.is_some() {
                return members_that_are(left, &Value::Set(right), false);
            }
            misses_are_comparable(&left, &right, &part, part.len())?;
            Ok(set_facts::subset(&left, part))
        }
        (Value::Set(listed), other) => members_that_are(listed, &other, false),
        (left, empty) if is_empty(&empty) => Ok(left),
        (left, right) => Ok(match exactly_tested_pair(&left, &right) {
            Some((left, right)) => left.difference(&right).into_value(),
            None => LazySet::Difference(left, right).into_value(),
        }),
    }
}

/// The elements of `listed` whose membership in `set` is `kept`.
fn members_that_are(listed: Arc<BTreeSet<Value>>, set: &Value, kept: bool) -> Result<Value> {
    let mut result = BTreeSet::new();
    for element in listed.iter() {
        if value_contains(set, element)? == kept {
            result.insert(element.clone());
        }
    }
    Ok(set_facts::subset(&listed, result))
}

/// An error when one of the `sets` of a `UNION` is no set.
pub(crate) fn all_sets(sets: &[Value]) -> Result<()> {
    match sets.iter().find(|set| !is_set(set)) {
        Some(other) => Err(not_a_union_element(other.clone())),
        None => Ok(()),
    }
}

fn not_a_union_element(value: Value) -> EvalError {
    EvalError::TypeMismatch {
        expected: "Set",
        got: value,
        context: Some("UNION element"),
        span: None,
    }
}

/// The union of the sets `sets`, in order.
pub(crate) fn union_of(sets: impl IntoIterator<Item = Value>) -> Result<Value> {
    let mut listed = BTreeSet::new();
    let mut infinite = Vec::new();
    for set in sets {
        match set {
            Value::Set(elements) => listed.extend(Arc::unwrap_or_clone(elements)),
            set if is_infinite(&set) => infinite.push(set),
            other => return Err(not_a_union_element(other)),
        }
    }
    infinite.into_iter().try_fold(Value::set(listed), union)
}

/// `sets[1] \X sets[2] \X ...`.
pub(crate) fn product(sets: Vec<Value>) -> Result<Value> {
    if let Some(other) = sets.iter().find(|set| !is_set(set)) {
        return Err(EvalError::type_mismatch("Set", other.clone()));
    }
    if sets.iter().any(is_empty) {
        return Ok(Value::set(BTreeSet::new()));
    }
    if sets.iter().any(is_infinite) {
        return Ok(LazySet::Product(sets).into_value());
    }
    let listed = sets.into_iter().map(listed).collect::<Result<Vec<_>>>()?;
    Ok(Value::set(tuples(&listed)))
}

fn tuples(sets: &[BTreeSet<Value>]) -> BTreeSet<Value> {
    if sets.iter().any(BTreeSet::is_empty) {
        return BTreeSet::new();
    }
    let mut prefixes: Vec<Vec<Value>> = vec![Vec::new()];
    for set in sets {
        prefixes = prefixes
            .iter()
            .flat_map(|prefix| {
                set.iter().map(move |element| {
                    let mut tuple = Vec::with_capacity(prefix.len() + 1);
                    tuple.extend_from_slice(prefix);
                    tuple.push(element.clone());
                    tuple
                })
            })
            .collect();
    }
    prefixes.into_iter().map(Value::tuple).collect()
}

/// [`records`], [`functions`] and [`subsets`] held by their parts, which are evaluated, however few
/// elements the set has. [`built`] gives the set that those give.
pub(crate) fn records_by_parts(fields: Vec<(Arc<str>, Value)>) -> Result<Value> {
    if let Some((_, other)) = fields.iter().find(|(_, set)| !is_set(set)) {
        return Err(EvalError::type_mismatch("Set", other.clone()));
    }
    Ok(match fields.iter().any(|(_, set)| is_empty(set)) {
        true => Value::set(BTreeSet::new()),
        false => LazySet::Records(fields.into_iter().collect()).into_value(),
    })
}

pub(crate) fn functions_by_parts(domain: Value, codomain: Value) -> Result<Value> {
    sets_or_error(&domain, &codomain)?;
    if is_empty(&domain) {
        return Ok(Value::set([Value::tuple(Vec::new())].into()));
    }
    Ok(match is_empty(&codomain) && has_an_element(&domain) {
        true => Value::set(BTreeSet::new()),
        false => LazySet::Functions(domain, codomain).into_value(),
    })
}

pub(crate) fn subsets_by_parts(set: Value) -> Result<Value> {
    match is_set(&set) {
        true => Ok(LazySet::Subsets(set).into_value()),
        false => Err(EvalError::type_mismatch("Set", set)),
    }
}

/// `set` as its expression gives it, where it or a part of it is held by its parts.
pub(crate) fn built(set: &Value) -> Result<Value> {
    let Value::LazySet(lazy) = set else {
        return Ok(set.clone());
    };
    one_level(|| match lazy.as_ref() {
        LazySet::Functions(domain, codomain) => functions(domain.clone(), built(codomain)?),
        LazySet::Subsets(whole) => subsets(built(whole)?),
        LazySet::Records(fields) => {
            let fields = fields
                .iter()
                .map(|(name, set)| Ok((name.clone(), built(set)?)));
            records(fields.collect::<Result<Vec<_>>>()?)
        }
        _ => Ok(set.clone()),
    })
}

/// `[name : set, ...]`.
pub(crate) fn records(fields: Vec<(Arc<str>, Value)>) -> Result<Value> {
    if let Some((_, other)) = fields.iter().find(|(_, set)| !is_set(set)) {
        return Err(EvalError::type_mismatch("Set", other.clone()));
    }
    let any = |test: fn(&Value) -> bool| fields.iter().any(|(_, set)| test(set));
    if any(is_empty) || any(is_infinite) {
        return records_by_parts(fields);
    }
    let listed = fields
        .into_iter()
        .map(|(name, set)| Ok((name, listed(set)?.into_iter().collect())))
        .collect::<Result<Vec<(Arc<str>, Vec<Value>)>>>()?;
    let records = cartesian_product_records(&listed);
    Ok(Value::set(records.into_iter().map(Value::record).collect()))
}

/// `[domain -> codomain]`: listed when both sets are and there are at most
/// [`MAX_LISTED_FUNCTIONS`] functions, and when one of them being empty decides it.
pub(crate) fn functions(domain: Value, codomain: Value) -> Result<Value> {
    match (domain, codomain) {
        (Value::Set(domain), Value::Set(codomain))
            if !domain.is_empty()
                && !codomain.is_empty()
                && function_count(domain.len(), codomain.len())
                    .is_some_and(|count| count <= MAX_LISTED_FUNCTIONS) =>
        {
            Ok(Value::set(maps(domain.as_ref(), codomain.as_ref())))
        }
        (domain, codomain) => functions_by_parts(domain, codomain),
    }
}

fn function_count(domain: usize, codomain: usize) -> Option<usize> {
    codomain.checked_pow(u32::try_from(domain).ok()?)
}

fn maps(domain: &BTreeSet<Value>, codomain: &BTreeSet<Value>) -> BTreeSet<Value> {
    let mut maps = vec![BTreeMap::new()];
    for key in domain {
        maps = maps
            .into_iter()
            .flat_map(|map| std::iter::repeat_n(map, codomain.len()).zip(codomain))
            .map(|(mut map, value)| {
                map.insert(key.clone(), value.clone());
                map
            })
            .collect();
    }
    maps.into_iter()
        .map(|map| {
            fn_as_tuple(&map)
                .map(Value::tuple)
                .unwrap_or_else(|| Value::func(map))
        })
        .collect()
}

/// `SUBSET set`, listed when `set` is and has at most as many elements as the limit
/// on listing its subsets.
pub(crate) fn subsets(set: Value) -> Result<Value> {
    match set {
        Value::Set(elements) if elements.len() <= crate::eval::enum_caps().powerset => {
            powerset(&elements.iter().cloned().collect::<Vec<_>>()).map(Value::set)
        }
        set if is_set(&set) => Ok(LazySet::Subsets(set).into_value()),
        other => Err(EvalError::type_mismatch("Set", other)),
    }
}

fn powerset(elements: &[Value]) -> Result<BTreeSet<Value>> {
    let n = elements.len();
    let max = crate::eval::enum_caps().powerset;
    if n > max {
        return Err(EvalError::domain_error(format!(
            "SUBSET of set with {n} elements is too large (max {max})"
        )));
    }
    Ok((0..(1u64 << n))
        .map(|mask| {
            let subset = elements
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, element)| element.clone())
                .collect();
            Value::set(subset)
        })
        .collect())
}

/// `Seq(set)`, whose one element is the empty sequence when `set` is empty.
pub(crate) fn sequences(set: Value) -> Result<Value> {
    match set {
        empty if is_empty(&empty) => Ok(Value::set([Value::tuple(Vec::new())].into())),
        set if is_set(&set) => Ok(LazySet::Sequences(set).into_value()),
        other => Err(EvalError::type_mismatch("Set", other)),
    }
}

/// The elements of a set that is a list of them; an error for any other set.
pub(crate) fn listed(set: Value) -> Result<BTreeSet<Value>> {
    match set {
        Value::Set(elements) => Ok(Arc::unwrap_or_clone(elements)),
        set if is_infinite(&set) => Err(not_enumerable(&set)),
        other => Err(EvalError::type_mismatch("Set", other)),
    }
}

/// The elements of `set` that `listing` asks for.
pub(crate) fn elements(set: &Value, listing: Listing) -> Result<BTreeSet<Value>> {
    match set {
        Value::Set(elements) => Ok(elements.as_ref().clone()),
        Value::IntSet(_) | Value::InfiniteSet(_) => match (listing, IntegerSet::of(set)) {
            (Listing::Witnesses, Some(integers)) => Ok(integers.members_within(WITNESS_BOUND)),
            _ => Err(not_enumerable(set)),
        },
        Value::LazySet(lazy) => one_level(|| lazy_elements(lazy, set, listing)),
        other => Err(EvalError::type_mismatch("Set", other.clone())),
    }
}

fn lazy_elements(lazy: &LazySet, set: &Value, listing: Listing) -> Result<BTreeSet<Value>> {
    let too_many = |sizes: &[usize]| {
        let product = sizes
            .iter()
            .try_fold(1usize, |product, size| product.checked_mul(*size));
        listing == Listing::Witnesses && product.is_none_or(|product| product > MAX_WITNESSES)
    };
    let enough =
        |found: &BTreeSet<Value>| listing == Listing::Witnesses && found.len() > MAX_WITNESSES;
    match lazy {
        LazySet::Sequences(_) => Err(EvalError::domain_error(format!(
            "{} cannot be enumerated (infinite set); use for membership tests only",
            format_value(set)
        ))),
        LazySet::Subsets(whole) if is_infinite_set(whole) => Err(not_enumerable(set)),
        LazySet::Subsets(whole) => {
            let whole: Vec<Value> = elements(whole, listing)?.into_iter().collect();
            if listing == Listing::Witnesses && too_many(&vec![2; whole.len()]) {
                return Ok(subsets_of_sizes(&whole, AllowedSizes::at_most(1)));
            }
            powerset(&whole)
        }
        LazySet::Functions(Value::Set(domain), codomain) => {
            let codomain = elements(codomain, listing)?;
            let count = function_count(domain.len(), codomain.len());
            if listing == Listing::Witnesses && count.is_none_or(|count| count > MAX_WITNESSES) {
                return Ok(codomain
                    .iter()
                    .flat_map(|value| maps(domain, &BTreeSet::from([value.clone()])))
                    .collect());
            }
            if count.is_none_or(|count| count > MAX_LISTED_FUNCTIONS) {
                return Err(not_enumerable(set));
            }
            Ok(maps(domain, &codomain))
        }
        LazySet::Functions(domain, Value::Set(codomain)) if codomain.len() == 1 => Ok(codomain
            .iter()
            .map(|value| constant_function(domain.clone(), value.clone()))
            .collect()),
        LazySet::Functions(..) => Err(not_enumerable(set)),
        LazySet::Product(sets) => {
            let listed = sets
                .iter()
                .map(|set| elements(set, listing))
                .collect::<Result<Vec<_>>>()?;
            if too_many(&listed.iter().map(BTreeSet::len).collect::<Vec<_>>()) {
                return Err(not_enumerable(set));
            }
            Ok(tuples(&listed))
        }
        LazySet::Records(fields) => {
            let listed = fields
                .iter()
                .map(|(name, set)| {
                    Ok((
                        name.clone(),
                        elements(set, listing)?.into_iter().collect::<Vec<_>>(),
                    ))
                })
                .collect::<Result<Vec<_>>>()?;
            if too_many(&listed.iter().map(|(_, set)| set.len()).collect::<Vec<_>>()) {
                return Err(not_enumerable(set));
            }
            let records = cartesian_product_records(&listed);
            Ok(records.into_iter().map(Value::record).collect())
        }
        LazySet::Filter(domain, predicate) => {
            if let Value::LazySet(whole) = domain
                && let LazySet::Subsets(base) = whole.as_ref()
                && let Some(sizes) = allowed_sizes(
                    &predicate.body,
                    &predicate.param,
                    &mut predicate.env.clone(),
                    &predicate.defs,
                )
            {
                let base: Vec<Value> = elements(base, listing)?.into_iter().collect();
                if listing == Listing::Witnesses && subset_count(base.len(), sizes) > MAX_WITNESSES
                {
                    return Err(not_enumerable(set));
                }
                return Ok(subsets_of_sizes(&base, sizes));
            }
            let mut kept = BTreeSet::new();
            each_applied(
                predicate,
                elements(domain, listing)?,
                Value::clone,
                |element, holds| match holds {
                    Value::Bool(true) => {
                        kept.insert(element);
                        Ok(())
                    }
                    Value::Bool(false) => Ok(()),
                    other => Err(EvalError::type_mismatch("Bool", other)),
                },
            )?;
            Ok(kept)
        }
        LazySet::Image(domain, element) => {
            let mut images = BTreeSet::new();
            each_applied(
                element,
                elements(domain, listing)?,
                Value::clone,
                |_, image| {
                    images.insert(image);
                    Ok(())
                },
            )?;
            Ok(images)
        }
        LazySet::Union(left, right) => {
            let mut all = elements(left, listing)?;
            if !enough(&all) {
                all.extend(elements(right, listing)?);
            }
            Ok(all)
        }
        LazySet::Intersection(left, right) => {
            let (source, other) = match elements(left, listing) {
                Ok(source) => (source, right),
                Err(_) => (elements(right, listing)?, left),
            };
            listed(members_that_are(Arc::new(source), other, true)?)
        }
        LazySet::Difference(left, right) => listed(members_that_are(
            Arc::new(elements(left, listing)?),
            right,
            false,
        )?),
        LazySet::UnionOf(sets) => {
            let mut all = BTreeSet::new();
            for set in elements(sets, listing)? {
                all.extend(elements(&set, listing)?);
                if enough(&all) {
                    break;
                }
            }
            Ok(all)
        }
    }
}

/// Elements of `set`, none when no witnesses can be listed.
fn witnesses(set: &Value) -> BTreeSet<Value> {
    elements(set, Listing::Witnesses).unwrap_or_default()
}

/// `value \in set`, decided from the parts of `set`.
pub(crate) fn contains(set: &LazySet, value: &Value) -> Result<bool> {
    one_level(|| contains_inner(set, value))
}

fn contains_inner(set: &LazySet, value: &Value) -> Result<bool> {
    match set {
        LazySet::Sequences(items) => {
            let sequence = match value {
                Value::Tuple(items) => Some(items.as_ref().clone()),
                Value::Fn(map) => fn_as_tuple(map),
                _ if is_untyped_model(value) => return Ok(false),
                _ => None,
            };
            match sequence {
                Some(sequence) => {
                    every_part_contained(sequence.iter().map(|item| value_contains(items, item)))
                }
                None => Err(not_a_member_or_undecided(value, MembersKind::Sequences)),
            }
        }
        LazySet::Subsets(whole) => match value {
            Value::Set(elements) => every_part_contained(
                elements
                    .iter()
                    .map(|element| value_contains(whole, element)),
            ),
            value if is_infinite(value) => is_subset(value, whole),
            _ => Err(not_a_member_kind(value, MembersKind::Subsets)),
        },
        LazySet::Functions(domain, codomain) => in_functions(value, domain, codomain),
        LazySet::Product(sets) => in_product(value, sets.len(), |(position, item)| {
            value_contains(&sets[position], item)
        }),
        LazySet::Records(fields) => match value {
            Value::Record(record) => {
                if record.len() != fields.len() {
                    return Ok(false);
                }
                every_part_contained(fields.iter().map(|(name, set)| match record.get(name) {
                    Some(field) => value_contains(set, field),
                    None => Ok(false),
                }))
            }
            _ if is_untyped_model(value) => Ok(false),
            Value::Tuple(items) if items.is_empty() => Ok(false),
            _ => Err(not_a_member_or_undecided(value, MembersKind::Records)),
        },
        LazySet::Filter(domain, predicate) => {
            Ok(value_contains(domain, value)? && holds(predicate, value.clone())?)
        }
        LazySet::Image(domain, _) => match witnesses_contain(set, value)? {
            true => Ok(true),
            false => Err(undecided_about("a membership", &[domain])),
        },
        LazySet::Union(left, right) => combined(MembershipOf::Union, value, left, right),
        LazySet::Intersection(left, right) => combined(MembershipOf::Intersect, value, left, right),
        LazySet::Difference(left, right) => combined(MembershipOf::SetMinus, value, left, right),
        LazySet::UnionOf(sets) => {
            for set in witnesses(sets) {
                match value_contains(&set, value) {
                    Ok(true) => return Ok(true),
                    Err(error) if !is_membership_error(&error) => return Err(error),
                    _ => {}
                }
            }
            Err(undecided_about("a membership", &[sets]))
        }
    }
}

fn witnesses_contain(set: &LazySet, value: &Value) -> Result<bool> {
    let whole = set.clone().into_value();
    match witnesses(&whole) {
        found if found.is_empty() => Ok(false),
        found => set_contains(&Arc::new(found), value),
    }
}

/// The membership of `value` in both sets, combined as the operator `of` does.
fn combined(of: MembershipOf, value: &Value, left: &Value, right: &Value) -> Result<bool> {
    let side = |set: &Value| match value_contains(set, value) {
        Err(error) if !is_membership_error(&error) => Err(error),
        kept => Ok(kept),
    };
    let left = side(left)?;
    let settles = matches!(of, MembershipOf::Union);
    match left {
        Ok(contained) if contained == settles => Ok(settles),
        left => combine(of, left, side(right)?),
    }
}

/// Whether every value of `function` passes `test`. A value that fails it decides
/// FALSE. All of them are known to pass it only when the expression of the function
/// is constant, and otherwise the question is undecided.
pub(crate) fn every_image(
    function: &LazyFunction,
    test: impl Fn(&Value) -> Result<bool>,
) -> Result<bool> {
    let undecided = || undecided_about("a membership", &[&function.domain]);
    let updated = function.updates.values().map(&test);
    match constant_image(function) {
        Some(image) => {
            every_part_contained(updated.chain(std::iter::once_with(|| match test(&image?) {
                Ok(true) => Ok(true),
                _ if !has_a_key_beyond_updates(function) => Err(undecided()),
                decided => decided,
            })))
        }
        None => every_part_contained(
            updated
                .chain(
                    witnesses(&function.domain)
                        .into_iter()
                        .map(|key| test(&apply(function, key)?)),
                )
                .chain(std::iter::once_with(|| Err(undecided()))),
        ),
    }
}

/// The value of `function` at every element of its domain that `EXCEPT` did not
/// change, when its expression does not depend on the element.
fn constant_image(function: &LazyFunction) -> Option<Result<Value>> {
    let closure = &function.values;
    (!expr_references(&closure.body, &closure.param))
        .then(|| body_value(closure, &mut closure.env.clone()))
}

/// Whether the domain of `function` certainly has an element that `EXCEPT` did not
/// change.
fn has_a_key_beyond_updates(function: &LazyFunction) -> bool {
    is_infinite_set(&function.domain)
        || size(&function.domain).is_some_and(|size| size > function.updates.len())
        || witnesses(&function.domain)
            .iter()
            .any(|key| !function.updates.contains_key(key))
}

/// The images of `1..length` under `function`, when that is its domain.
pub(crate) fn as_sequence(function: &LazyFunction, length: usize) -> Result<Option<Vec<Value>>> {
    let indices: Vec<Value> = (1i64..).take(length).map(Value::Int).collect();
    match sets_equal(
        &function.domain,
        &Value::set(indices.iter().cloned().collect()),
    )? {
        true => indices
            .into_iter()
            .map(|index| apply(function, index))
            .collect::<Result<_>>()
            .map(Some),
        false => Ok(None),
    }
}

/// The two components of `value` when it is a pair.
pub(crate) fn as_pair(value: &Value) -> Result<Option<(Value, Value)>> {
    let of = |items: &[Value]| match items {
        [first, second] => Some((first.clone(), second.clone())),
        _ => None,
    };
    match value {
        Value::Tuple(items) => Ok(of(items)),
        Value::LazyFn(function) => Ok(as_sequence(function, 2)?.as_deref().and_then(of)),
        _ => Ok(None),
    }
}

/// `value` in the product of `length` sets, `contains` testing a component in the
/// set at its position.
pub(crate) fn in_product(
    value: &Value,
    length: usize,
    contains: impl FnMut((usize, &Value)) -> Result<bool>,
) -> Result<bool> {
    let each = |items: &[Value]| every_part_contained(items.iter().enumerate().map(contains));
    match value {
        Value::Tuple(items) if items.len() == length => each(items),
        Value::LazyFn(function) => match as_sequence(function, length)? {
            Some(items) => each(&items),
            None => Ok(false),
        },
        Value::Tuple(_) | Value::Fn(_) | Value::Record(_) => Ok(false),
        Value::Model(_) if is_untyped_model(value) => Ok(false),
        Value::Model(_)
        | Value::Bool(_)
        | Value::Int(_)
        | Value::Str(_)
        | Value::Set(_)
        | Value::IntSet(_)
        | Value::InfiniteSet(_)
        | Value::LazySet(_) => Err(not_a_member_kind(value, MembersKind::Tuples)),
    }
}

/// The error for `value \in` a set of sequences or records, `value` being neither
/// or a function that its domain does not tell to be one.
pub(crate) fn not_a_member_or_undecided(value: &Value, members: MembersKind) -> EvalError {
    match value {
        Value::LazyFn(function) if !is_infinite_set(&function.domain) => {
            undecided_about("a membership", &[&function.domain])
        }
        _ => not_a_member_kind(value, members),
    }
}

/// `value \in [domain -> codomain]`.
pub(crate) fn in_functions(value: &Value, domain: &Value, codomain: &Value) -> Result<bool> {
    match value.as_function() {
        AsFunction::Listed(map) => {
            if !sets_equal(&Value::set(map.keys().cloned().collect()), domain)? {
                return Ok(false);
            }
            every_part_contained(map.values().map(|image| value_contains(codomain, image)))
        }
        AsFunction::Unlisted(function) => every_part_contained(
            std::iter::once(sets_equal(&function.domain, domain)).chain(std::iter::once_with(
                || every_image(function, |image| value_contains(codomain, image)),
            )),
        ),
        AsFunction::NotAFunction => match value {
            _ if is_untyped_model(value) => Ok(false),
            _ => Err(not_a_member_kind(value, MembersKind::Functions)),
        },
    }
}

/// The number of elements of a set as far as its parts decide it.
pub(crate) fn size(set: &Value) -> Option<usize> {
    match set {
        Value::Set(elements) => Some(elements.len()),
        Value::LazySet(lazy) => one_level(|| match lazy.as_ref() {
            LazySet::Functions(domain, codomain) => match size(codomain)? {
                0 => has_an_element(domain).then_some(0),
                1 => Some(1),
                images => function_count(size(domain)?, images),
            },
            LazySet::Subsets(whole) => 1usize.checked_shl(u32::try_from(size(whole)?).ok()?),
            LazySet::Product(sets) => sets
                .iter()
                .map(size)
                .try_fold(1usize, |product, size| product.checked_mul(size?)),
            LazySet::Records(fields) => fields
                .values()
                .map(size)
                .try_fold(1usize, |product, size| product.checked_mul(size?)),
            _ => None,
        }),
        _ => None,
    }
}

pub(crate) fn cardinality(set: &Value) -> Result<Value> {
    if !is_set(set) {
        return Err(EvalError::type_mismatch("Set", set.clone()));
    }
    if let Some(size) = size(set).and_then(|size| i64::try_from(size).ok()) {
        return Ok(Value::Int(size));
    }
    if is_infinite_set(set) {
        return Err(EvalError::domain_error(format!(
            "cannot compute the cardinality of the infinite set {}",
            format_value(set)
        )));
    }
    Err(undecided_about("a cardinality", &[set]))
}

/// Whether the parts of `set` show that it is finite, whatever its size.
fn is_certainly_finite(set: &Value) -> bool {
    let holds_no_more_than = |set: &Value, count| size(set).is_some_and(|size| size <= count);
    let is_finite_product = |sets: &mut dyn Iterator<Item = &Value>| {
        let mut all_finite = true;
        for set in sets {
            if holds_no_more_than(set, 0) {
                return true;
            }
            all_finite = all_finite && is_certainly_finite(set);
        }
        all_finite
    };
    match set {
        Value::Set(_) => true,
        Value::LazySet(lazy) => one_level(|| match lazy.as_ref() {
            LazySet::Sequences(elements) => holds_no_more_than(elements, 0),
            LazySet::Subsets(whole)
            | LazySet::Filter(whole, _)
            | LazySet::Image(whole, _)
            | LazySet::Difference(whole, _) => is_certainly_finite(whole),
            LazySet::Functions(domain, codomain) => {
                holds_no_more_than(domain, 0)
                    || holds_no_more_than(codomain, 1)
                    || (is_certainly_finite(domain) && is_certainly_finite(codomain))
            }
            LazySet::Product(sets) => is_finite_product(&mut sets.iter()),
            LazySet::Records(fields) => is_finite_product(&mut fields.values()),
            LazySet::Union(left, right) => is_certainly_finite(left) && is_certainly_finite(right),
            LazySet::Intersection(left, right) => {
                is_certainly_finite(left) || is_certainly_finite(right)
            }
            LazySet::UnionOf(sets) => match sets {
                Value::LazySet(subsets) => match subsets.as_ref() {
                    LazySet::Subsets(whole) => is_certainly_finite(whole),
                    _ => false,
                },
                _ => false,
            },
        }),
        _ => false,
    }
}

pub(crate) fn is_finite(set: &Value) -> Result<bool> {
    match set {
        set if !is_set(set) => Err(EvalError::type_mismatch("Set", set.clone())),
        set if is_infinite_set(set) => Ok(false),
        set if is_certainly_finite(set) => Ok(true),
        set => Err(undecided_about("whether a set is finite", &[set])),
    }
}

/// Whether the parts show that `left` is a subset of `right`: exactly for sets of
/// integers and finite sets, and where the operators are monotonic (`{n \in S : P}`
/// is in what `S` is in, `Seq(S)` in `Seq(T)` when `S` is in `T`).
fn included(left: &Value, right: &Value) -> Result<bool> {
    one_level(|| included_by_parts(left, right))
}

fn included_by_parts(left: &Value, right: &Value) -> Result<bool> {
    if without_noting(|| left == right) {
        return Ok(true);
    }
    if let Some((left, right)) = exact_pair(left, right) {
        return Ok(left.is_subset(&right));
    }
    let every = |pairs: &mut dyn Iterator<Item = (&Value, &Value)>| {
        for (left, right) in pairs {
            if !included(left, right)? {
                return Ok(false);
            }
        }
        Ok(true)
    };
    let lazy = |value: &Value| match value {
        Value::LazySet(set) => Some(set.clone()),
        _ => None,
    };
    let (left_parts, right_parts) = (lazy(left), lazy(right));
    let by_operator = match (left_parts.as_deref(), right_parts.as_deref()) {
        (Some(LazySet::Subsets(l)), Some(LazySet::Subsets(r)))
        | (Some(LazySet::Sequences(l)), Some(LazySet::Sequences(r))) => included(l, r)?,
        (Some(LazySet::Functions(ld, lc)), Some(LazySet::Functions(rd, rc))) => {
            included(ld, rd)? && included(rd, ld)? && included(lc, rc)?
        }
        (Some(LazySet::Product(l)), Some(LazySet::Product(r))) if l.len() == r.len() => {
            every(&mut l.iter().zip(r))?
        }
        (Some(LazySet::Records(l)), Some(LazySet::Records(r))) if l.keys().eq(r.keys()) => {
            every(&mut l.values().zip(r.values()))?
        }
        (Some(LazySet::Filter(l, p)), Some(LazySet::Filter(r, q)))
        | (Some(LazySet::Image(l, p)), Some(LazySet::Image(r, q)))
            if without_noting(|| p == q) =>
        {
            included(l, r)?
        }
        _ => false,
    };
    if by_operator {
        return Ok(true);
    }
    let within = match left_parts.as_deref() {
        Some(LazySet::Filter(whole, _) | LazySet::Difference(whole, _)) => included(whole, right)?,
        Some(LazySet::Intersection(a, b)) => included(a, right)? || included(b, right)?,
        Some(LazySet::Union(a, b)) => is_part(a, right)? && is_part(b, right)?,
        _ => false,
    };
    if within {
        return Ok(true);
    }
    match right_parts.as_deref() {
        Some(LazySet::Union(a, b)) => Ok(is_part(left, a)? || is_part(left, b)?),
        Some(LazySet::Intersection(a, b)) => Ok(is_part(left, a)? && is_part(left, b)?),
        _ => Ok(false),
    }
}

/// Whether the parts show that `left` is not a subset of `right`, both built by the
/// same operator: `SUBSET S` is in `SUBSET T`, and `Seq(S)` in `Seq(T)`, only when
/// `S` is in `T`; a product or set of records or functions that is not empty only
/// when its parts are in the parts of the other, and the domains are equal.
fn not_included(left: &Value, right: &Value) -> Result<bool> {
    let (Value::LazySet(left), Value::LazySet(right)) = (left, right) else {
        return Ok(false);
    };
    let excluded = |included: Result<bool>| match included {
        Err(error) if !is_membership_error(&error) => Err(error),
        included => Ok(matches!(included, Ok(false))),
    };
    let outside = |left: &Value, right: &Value| excluded(is_subset(left, right));
    let any_outside = |pairs: &mut dyn Iterator<Item = (&Value, &Value)>| {
        for (left, right) in pairs {
            if outside(left, right)? {
                return Ok(true);
            }
        }
        Ok(false)
    };
    one_level(|| match (left.as_ref(), right.as_ref()) {
        (LazySet::Subsets(l), LazySet::Subsets(r))
        | (LazySet::Sequences(l), LazySet::Sequences(r)) => outside(l, r),
        (LazySet::Functions(ld, lc), LazySet::Functions(rd, rc)) => Ok(is_nonempty(lc)
            && (excluded(sets_equal(ld, rd))? || (is_nonempty(ld) && outside(lc, rc)?))),
        (LazySet::Product(l), LazySet::Product(r)) => {
            Ok(l.iter().all(is_nonempty)
                && (l.len() != r.len() || any_outside(&mut l.iter().zip(r))?))
        }
        (LazySet::Records(l), LazySet::Records(r)) => Ok(l.values().all(is_nonempty)
            && (!l.keys().eq(r.keys()) || any_outside(&mut l.values().zip(r.values()))?)),
        _ => Ok(false),
    })
}

/// Whether `set` certainly has an element.
fn is_nonempty(set: &Value) -> bool {
    has_an_element(set) || !witnesses(set).is_empty()
}

/// [`included`], with a finite `left` tested element by element.
fn is_part(left: &Value, right: &Value) -> Result<bool> {
    match left {
        Value::Set(elements) => {
            if let Value::Set(others) = right
                && noted_by(|| elements.is_subset(others)) == (true, None)
            {
                return Ok(true);
            }
            every_part_contained(
                elements
                    .iter()
                    .map(|element| value_contains(right, element)),
            )
        }
        _ => included(left, right),
    }
}

/// `left \subseteq right`.
pub(crate) fn is_subset(left: &Value, right: &Value) -> Result<bool> {
    sets_or_error(left, right)?;
    if matches!(left, Value::Set(_)) || exact_pair(left, right).is_some() {
        return is_part(left, right);
    }
    if included(left, right)? {
        return Ok(true);
    }
    if (is_infinite_set(left) && matches!(right, Value::Set(_))) || not_included(left, right)? {
        return Ok(false);
    }
    let found = witnesses(left);
    match every_part_contained(found.iter().map(|element| value_contains(right, element)))? {
        true => Err(undecided_about("an inclusion", &[left, right])),
        false => Ok(false),
    }
}

/// `left = right` for two sets.
pub(crate) fn sets_equal(left: &Value, right: &Value) -> Result<bool> {
    sets_or_error(left, right)?;
    if !matches!(left, Value::LazySet(_)) && !matches!(right, Value::LazySet(_)) {
        return values_equal(left, right);
    }
    if without_noting(|| left == right) {
        return Ok(true);
    }
    let finite = |value: &Value| matches!(value, Value::Set(_));
    if (is_infinite_set(left) && finite(right)) || (finite(left) && is_infinite_set(right)) {
        return Ok(false);
    }
    if let (Some(left), Some(right)) = (size(left), size(right))
        && left != right
    {
        return Ok(false);
    }
    if !finite(left) && !finite(right) && included(left, right)? && included(right, left)? {
        return Ok(true);
    }
    if not_included(left, right)? || not_included(right, left)? {
        return Ok(false);
    }
    let sides = match finite(left) {
        true => [(right, left), (left, right)],
        false => [(left, right), (right, left)],
    };
    let found = sides.into_iter().flat_map(|(source, other)| {
        let contained = move |element: Value| value_contains(other, &element);
        witnesses(source).into_iter().map(contained)
    });
    match every_part_contained(found)? {
        true => Err(undecided_about("an equality", &[left, right])),
        false => Ok(false),
    }
}

/// `left = right` for two functions of which one is lazy.
pub(crate) fn functions_equal(left: &Value, right: &Value) -> Result<bool> {
    if without_noting(|| left == right) {
        return Ok(true);
    }
    let (Some(left_domain), Some(right_domain)) = (left.function_domain(), right.function_domain())
    else {
        return Ok(false);
    };
    if !sets_equal(&left_domain, &right_domain)? {
        return Ok(false);
    }
    let updated = [left, right]
        .into_iter()
        .flat_map(|function| match function {
            Value::LazyFn(function) => function.updates.keys().cloned().collect(),
            _ => Vec::new(),
        });
    let image =
        |function: &Value, key: &Value| super::helpers::apply_fn_value(function, key.clone());
    let same_images = every_part_contained(
        updated
            .chain(witnesses(&left_domain))
            .map(|key| values_equal(&image(left, &key)?, &image(right, &key)?)),
    )?;
    if !same_images {
        return Ok(false);
    }
    if let (Value::LazyFn(left), Value::LazyFn(right)) = (left, right)
        && let (Some(left_image), Some(right_image)) = (constant_image(left), constant_image(right))
    {
        let equal = values_equal(&left_image?, &right_image?);
        let one_key_has_both = is_infinite_set(&left.domain)
            || size(&left.domain)
                .is_some_and(|size| size > left.updates.len() + right.updates.len());
        if one_key_has_both || matches!(equal, Ok(true)) {
            return equal;
        }
    }
    Err(undecided_about("an equality", &[left, right]))
}

/// `function[key]`.
pub(crate) fn apply(function: &LazyFunction, key: Value) -> Result<Value> {
    if let Some(updated) = function.updates.get(&key) {
        return Ok(updated.clone());
    }
    if !value_contains(&function.domain, &key)? {
        return Err(EvalError::domain_error(format!(
            "key {} not in function domain",
            format_value(&key)
        )));
    }
    applied(&function.values, key)
}

/// `[function EXCEPT ![key] = value]`, `key` being in the domain.
pub(crate) fn updated(function: &LazyFunction, key: Value, value: Value) -> Value {
    let mut updated = function.clone();
    updated.updates.insert(key, value);
    updated.into_value()
}

#[cfg(test)]
mod tests {
    use super::super::compare::{OnMismatch, with_on_mismatch};
    use super::*;

    fn value(source: &str) -> Result<Value> {
        let mut env = Env::new();
        crate::stdlib::load_builtins(&mut env);
        let expr = crate::parser::parse_expr(source).expect("an expression");
        eval(&expr, &mut env, &Definitions::new())
    }

    fn holds(source: &str) -> std::result::Result<bool, String> {
        match value(source) {
            Ok(Value::Bool(value)) => Ok(value),
            Ok(other) => panic!("{source} is not a boolean: {other:?}"),
            Err(error) => Err(error.to_string()),
        }
    }

    #[test]
    fn sets_of_integers_are_compared_as_the_infinite_sets_they_are() {
        for (source, expected) in [
            (r"Nat = 0..100", false),
            (r"0..100 # Nat", true),
            (r"<<Nat>> = <<0..100>>", false),
            (r"Nat \in {0..100}", false),
            (r"Nat \subseteq 0..100", false),
            (r"Nat \subseteq Int", true),
            (r"Int \subseteq Nat", false),
            (r"Nat \in SUBSET Int", true),
            (r"Int \in SUBSET Nat", false),
            (r"Nat \cup {1000} = Nat", true),
            (r"Nat \cup {-1} = -1..100", false),
            (r"Nat \ (0..95) = 96..100", false),
            (r"Nat \cup (Int \ Nat) = Int", true),
            (r"1000 \in UNION {Nat, {1}}", true),
            (r"IsFiniteSet(Nat \ {0})", false),
            (r"STRING \subseteq STRING", true),
        ] {
            assert_eq!(holds(source), Ok(expected), "{source}");
        }
    }

    #[test]
    fn inclusion_of_a_set_that_is_not_enumerated_follows_from_its_operators() {
        for (source, expected) in [
            (r"{n \in Nat : n > 5} \subseteq Int", true),
            (r"{n \in Int : n > -5} \subseteq Nat", false),
            (r"Nat \X Nat \subseteq Int \X Int", true),
            (r"[{1} -> Nat] \subseteq [{1} -> Int]", true),
            (r"[a : Nat] \subseteq [a : Int]", true),
            (r"Seq(Nat) \subseteq Seq(Int)", true),
            (r"SUBSET Nat \subseteq SUBSET Int", true),
            (r"{n \in Nat : n > 5} \in SUBSET Nat", true),
            (r"Nat \X {} = {}", true),
        ] {
            assert_eq!(holds(source), Ok(expected), "{source}");
        }
    }

    #[test]
    fn a_set_of_functions_into_one_element_has_one_element() {
        for (source, expected) in [
            (r"Cardinality([Nat -> {1}]) = 1", Ok(true)),
            (r"Cardinality([Nat -> SUBSET {}]) = 1", Ok(true)),
            (r"Cardinality([Nat -> {}]) = 0", Ok(true)),
            (r"Cardinality([[Nat -> {1}] -> {2, 3}]) = 2", Ok(true)),
            (r"IsFiniteSet([Nat -> [Nat -> {1}]])", Ok(true)),
        ] {
            assert_eq!(holds(source), expected, "{source}");
        }
        let undecided = r"Cardinality([{n \in Nat : n > 1000} -> {}]) = 0";
        assert!(holds(undecided).is_err());
    }

    #[test]
    fn sets_built_the_same_way_are_equal() {
        for source in [
            r"[{1} -> Nat] = [{1} -> Nat]",
            r"[Nat -> {1}] = [Nat -> {1}]",
            r"[a : Nat, b : {1}] = [a : Nat, b : {1}]",
            r"Nat \X {1} = (Int \cap Nat) \X {1}",
            r"{n \in Nat : n > 5} = {n \in Nat : n > 5}",
            r"Nat \X {1} # Int \X {1}",
        ] {
            assert_eq!(holds(source), Ok(true), "{source}");
        }
    }

    #[test]
    fn a_set_nested_as_deep_as_an_operator_recurses_is_no_stack_overflow() {
        let nested = || {
            (0..200_000).fold(Value::IntSet(crate::ast::IntDomain::Nat), |set, i| {
                match i % 2 {
                    0 => LazySet::Difference(set, Value::set([Value::Int(i)].into())).into_value(),
                    _ => LazySet::Union(set, Value::set([Value::Int(-i)].into())).into_value(),
                }
            })
        };
        let (left, right) = (nested(), nested());
        assert!(left == right);
        assert!(value_contains(&left, &Value::Int(1_000_000)).expect("a verdict"));
        assert!(!value_contains(&left, &Value::Int(500)).expect("a verdict"));
        assert!(is_infinite_set(&left));
        assert_eq!(
            unlisted_part(&left).as_deref(),
            Some("the infinite set Nat")
        );
    }

    #[test]
    fn a_set_of_too_many_functions_is_held_by_its_parts() {
        for (source, expected) in [
            (r"[i \in 1..20 |-> i] \in [1..20 -> 1..20]", true),
            (r"[i \in 1..20 |-> i] \in [1..20 -> 1..19]", false),
            (r"[1..20 -> 1..20] = [1..20 -> 1..20]", true),
            (r"[1..20 -> 1..20] \subseteq [1..20 -> Nat]", true),
            (r"[1..20 -> 1..20] # {}", true),
            (r"IsFiniteSet([1..10 -> 1..20])", true),
            (r"Cardinality([1..10 -> 1..20]) = 20^10", true),
            (r"[1..3 -> 1..2] = [1..3 -> {1, 2}]", true),
        ] {
            assert_eq!(holds(source), Ok(expected), "{source}");
        }
        let error = holds(r"\E f \in [1..20 -> 1..20] : f[1] = 1").expect_err("no list");
        assert!(error.contains("too large to enumerate"), "{error}");
    }

    #[test]
    fn the_elements_that_may_settle_a_question_are_limited_in_number() {
        for source in [
            r"{s \in SUBSET Nat : Cardinality(s) <= 3}",
            r"SUBSET {n \in Nat : n < 18}",
            r"UNION {[{n} -> Nat] : n \in 0..299}",
            r"UNION {(n * 1000)..(n * 1000 + 300) : n \in Nat}",
            r"Nat \X Nat \X Nat",
            r"[1..3 -> Nat]",
        ] {
            let count = witnesses(&value(source).expect("a set")).len();
            assert!(count < MAX_WITNESSES + 200, "{source}: {count}");
        }
        assert_eq!(
            holds(r"{7} \in {s \cup {} : s \in SUBSET {n \in Nat : n < 18}}"),
            Ok(true)
        );
    }

    /// The scenario matcher and the inference engine read a comparison TLC cannot
    /// make as FALSE, which a question nothing decides is not.
    #[test]
    fn a_function_that_may_be_a_sequence_is_undecided_in_every_mode() {
        let pair = r"[n \in {m \in Nat : m = 1 \/ m = 2} |-> 5]";
        for set in ["Seq(Nat)", r"Nat \X Nat", "[a : Nat]"] {
            for source in [
                format!(r"{pair} \in {set}"),
                format!(r"LET S == {set} IN {pair} \in S"),
            ] {
                let found = with_on_mismatch(OnMismatch::False, || holds(&source));
                assert!(found.is_err(), "{source}: {found:?}");
            }
        }
    }

    #[test]
    fn an_error_shows_the_expression_a_set_is_built_with() {
        for source in [
            r"{n \in Nat : n % 2 = 0 /\ (n > 5 \/ n + 1 < 3)}",
            r"{(n + 1) * 2 : n \in Nat}",
            r"{n \in Nat : ~(n = 1) => <<n, -n>> \in (Nat \cup {5}) \X Int}",
            r"{n \in Nat : n - (1 - n) = 2^n}",
            r"{n \in Nat : \A m \in 0..(n - 1): SUBSET (0..m) # {{}}}",
        ] {
            let set = value(source).expect("a set");
            assert_eq!(format_value(&set), source);
        }
    }

    #[test]
    fn a_question_that_needs_every_element_is_an_error() {
        for source in [
            r"{n \in Nat : n > 5} = 6..100",
            r"{n \in Nat : n > 5} # 6..100",
            r"{{n \in Nat : n > 5}} = {6..100}",
            r"{n \in Nat : n > 5} \subseteq 0..100",
            r"{n \in Nat : n > 5} \in SUBSET (0..100)",
            r"{n \in Nat : n > 5} \in {6..100}",
            r"Nat \ {n \in Nat : n > 5} = 0..5",
            r"1000 \in {n + 0 : n \in Nat}",
            r"Cardinality(Nat) = 101",
            r"Cardinality({n \in Nat : n > 5}) = 95",
            r"IsFiniteSet({n \in Nat : n > 5})",
        ] {
            let error = holds(source).expect_err(source);
            assert!(error.contains("infinite set Nat"), "{source}: {error}");
        }
    }

    #[test]
    fn a_set_held_in_another_value_keeps_its_elements() {
        for source in [
            r"1000 \in <<{n \in Nat : n > 5}>>[1]",
            r"1000 \in [a |-> {n \in Nat : n > 5}].a",
            r"1000 \in [i \in {1} |-> {n \in Nat : n > i}][1]",
            r"1000 \in (1 :> {n \in Nat : n > 5})[1]",
            r"1000 \in [[i \in {1} |-> {1}] EXCEPT ![1] = {n \in Nat : n > 5}][1]",
            r"\A S \in {{n \in Nat : n > 5}} : 1000 \in S",
            r"\A S \in {{n \in Nat : n > i} : i \in {5}} : 1000 \in S",
            r"1000 \in <<Nat>>[1]",
            r"<<{n \in Nat : n > 5}>> = <<{n \in Nat : n > 5}>>",
        ] {
            assert_eq!(holds(source), Ok(true), "{source}");
        }
    }

    /// Sets that only their elements could tell apart have no order, which a set
    /// of them needs, so building one is an error wherever it happens.
    #[test]
    fn a_comparison_that_no_rule_decides_is_an_error() {
        for source in [
            r"{{n \in Nat : n > 5}, {n \in Nat : n > 6}} # {}",
            r"{n \in Nat : n > 5} \in {{n \in Nat : n > 5 /\ TRUE}}",
            r"({n \in Nat : n > 5} :> 1) @@ ({n \in Nat : n > 6} :> 2) # <<>>",
        ] {
            let error = holds(source).expect_err(source);
            assert!(error.contains("infinite set Nat"), "{source}: {error}");
        }
        assert_eq!(
            holds("1 = 1"),
            Ok(true),
            "the note does not outlive its error"
        );
    }

    #[test]
    fn a_difference_within_the_bound_decides() {
        for (source, expected) in [
            (r"{n \in Nat : n > 5} = 0..100", false),
            (r"Nat \X {1} = (0..100) \X {1}", false),
            (r"0 \in {2 * n : n \in Nat} \cup {1}", true),
            (r"1 \in {2 * n : n \in Nat} \cup {1}", true),
            (r"1 \in Nat \cup {2 * n : n \in Nat}", true),
            (r"-1 \in Nat \cap {2 * n : n \in Nat}", false),
            (r"<<1, -1>> \in {2 * n : n \in Nat} \X Nat", false),
            (r"{n \in Nat : n > 5} \subseteq 0..50", false),
            (r"{n \in Nat : n > 5} = {n \in Nat : n > 6}", false),
            (r"5 \in {n + 0 : n \in Nat}", true),
            (r"[n \in 0..100 |-> 0] \in [Nat -> {0}]", false),
            (r"[n \in Nat |-> 0] = [n \in 0..100 |-> 0]", false),
        ] {
            assert_eq!(holds(source), Ok(expected), "{source}");
        }
    }
}
