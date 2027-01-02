//! The operators of the `Bags` module, as the module defines them.
//!
//! A bag is a function from its elements to how many times each is in it, but most of
//! the definitions have a value for other functions too. They look an element up in the
//! domain of a bag, so an element that cannot be compared with those of the bag is TLC's
//! error, and so is adding or comparing a count that is not an integer.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};

use super::Definitions;
use super::combinatorics::enumerate_subbags;
use super::compare::{
    domain_is_comparable, entries_at, entry_at, every_part_contained, has_a_comparable_domain,
    lenient_membership, value_contains,
};
use super::core::eval;
use super::error::{EvalError, Result};
use super::helpers::{eval_fn, eval_set, function_map};
use super::infinite_sets;
use crate::ast::{AsFunction, Env, Expr, Value};
use crate::lazy_value::noted_by;

type Counts = BTreeMap<Value, Value>;

fn integer(count: &Value) -> Result<i64> {
    match count {
        Value::Int(count) => Ok(*count),
        other => Err(EvalError::TypeMismatch {
            expected: "Int",
            got: other.clone(),
            context: Some("the count of an element of a bag"),
            span: None,
        }),
    }
}

/// Whether the order of `value` among others decides whether they are equal at no cost.
fn is_atom(value: &Value) -> bool {
    matches!(
        value,
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_)
    )
}

fn sum(left: i64, right: i64) -> Result<i64> {
    left.checked_add(right)
        .ok_or_else(|| EvalError::domain_error("integer overflow in the counts of a bag"))
}

/// The value the function `bag` has at `element`, `None` outside its domain.
fn count_at(bag: &Value, element: &Value) -> Result<Option<Value>> {
    if let Value::Fn(counts) = bag {
        return Ok(entry_at(counts, element)?.cloned());
    }
    match bag.as_function() {
        AsFunction::Listed(counts) => Ok(entry_at(&counts, element)?.cloned()),
        AsFunction::Unlisted(function) => {
            lenient_membership(|| value_contains(&function.domain, element))?
                .then(|| infinite_sets::apply(function, element.clone()))
                .transpose()
        }
        AsFunction::NotAFunction => Err(EvalError::type_mismatch("Fn", bag.clone())),
    }
}

/// `counts` with those of `bag` added, element by element. The count of an element that
/// only one of them has is kept as it is.
fn with_counts(mut counts: Counts, bag: Counts) -> Result<Counts> {
    let before = entries_at(&counts, &bag)?;
    let added = before
        .into_iter()
        .zip(bag)
        .map(|(before, (element, count))| match before {
            Some(before) => {
                sum(integer(before)?, integer(&count)?).map(|total| (element, Value::Int(total)))
            }
            None => Ok((element, count)),
        })
        .collect::<Result<Vec<_>>>()?;
    counts.extend(added);
    Ok(counts)
}

pub(super) fn is_a_bag(bag: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let is_count = |count: &Value| matches!(count, Value::Int(n) if *n >= 1);
    Ok(Value::Bool(match eval(bag, env, defs)?.as_function() {
        AsFunction::Listed(counts) => counts.values().all(is_count),
        AsFunction::Unlisted(function) => {
            infinite_sets::every_image(function, |count| Ok(is_count(count)))?
        }
        AsFunction::NotAFunction => false,
    }))
}

pub(super) fn bag_to_set(bag: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let bag = eval(bag, env, defs)?;
    bag.function_domain()
        .ok_or_else(|| EvalError::type_mismatch("Fn", bag))
}

pub(super) fn set_to_bag(set: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let elements = eval_set(set, env, defs)?;
    Ok(Value::func(
        elements
            .into_iter()
            .map(|element| (element, Value::Int(1)))
            .collect(),
    ))
}

pub(super) fn bag_in(
    element: &Expr,
    bag: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let element = eval(element, env, defs)?;
    let bag = eval(bag, env, defs)?;
    Ok(Value::Bool(count_at(&bag, &element)?.is_some()))
}

pub(super) fn copies_in(
    element: &Expr,
    bag: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let element = eval(element, env, defs)?;
    let bag = eval(bag, env, defs)?;
    Ok(count_at(&bag, &element)?.unwrap_or(Value::Int(0)))
}

pub(super) fn bag_add(
    left: &Expr,
    right: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let left = eval_fn(left, env, defs)?;
    let right = eval_fn(right, env, defs)?;
    for count in left.values().chain(right.values()) {
        integer(count)?;
    }
    with_counts(left, right).map(Value::func)
}

pub(super) fn bag_sub(
    left: &Expr,
    right: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let left = eval_fn(left, env, defs)?;
    let right = eval(right, env, defs)?;
    let taken = match function_map_if_listed(&right)? {
        Some(right) => entries_at(&right, &left)?
            .into_iter()
            .map(|count| count.cloned())
            .collect(),
        None => left
            .keys()
            .map(|element| count_at(&right, element))
            .collect::<Result<Vec<_>>>()?,
    };
    let mut rest = Counts::new();
    for ((element, count), taken) in left.into_iter().zip(taken) {
        let count = integer(&count)?;
        let taken = taken.as_ref().map_or(Ok(0), integer)?;
        let difference = count
            .checked_sub(taken)
            .ok_or_else(|| EvalError::domain_error("integer overflow in the counts of a bag"))?;
        if difference > 0 {
            rest.insert(element, Value::Int(difference));
        }
    }
    Ok(Value::func(rest))
}

fn function_map_if_listed(bag: &Value) -> Result<Option<Counts>> {
    match bag.as_function() {
        AsFunction::Listed(counts) => Ok(Some(counts.into_owned())),
        AsFunction::Unlisted(_) => Ok(None),
        AsFunction::NotAFunction => Err(EvalError::type_mismatch("Fn", bag.clone())),
    }
}

pub(super) fn bag_union(bags: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let bags = eval_set(bags, env, defs)?;
    if let (1, Some(bag @ Value::LazyFn(_))) = (bags.len(), bags.first()) {
        return Ok(bag.clone());
    }
    let bags = bags
        .into_iter()
        .map(|bag| match function_map(&bag)? {
            Some(counts) => Ok(counts),
            None => Err(EvalError::TypeMismatch {
                expected: "Bag (Fn)",
                got: bag,
                context: Some("BagUnion element"),
                span: None,
            }),
        })
        .collect::<Result<Vec<_>>>()?;
    let entries = bags.iter().flatten();
    let copied = entries.map(|(element, count)| (element.clone(), count.clone()));
    let (counts, undecided) = noted_by(|| added_up(copied));
    match counts {
        Ok(counts) if undecided.is_none() && has_a_comparable_domain(&counts) => {
            Ok(Value::func(counts))
        }
        _ => union(bags).map(Value::func),
    }
}

/// The sum of `bags`, each half added up alone: a bag that is added to a much larger one
/// has its elements compared with all of those.
fn union(mut bags: Vec<Counts>) -> Result<Counts> {
    if bags.len() < 2 {
        return Ok(bags.pop().unwrap_or_default());
    }
    let second = bags.split_off(bags.len() / 2);
    with_counts(union(bags)?, union(second)?)
}

pub(super) fn sq_subseteq(
    left: &Expr,
    right: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let left = eval_fn(left, env, defs)?;
    let right = eval(right, env, defs)?;
    let mut counts = Vec::with_capacity(left.len());
    let is_included = every_part_contained(left.iter().map(|(element, count)| {
        let other = count_at(&right, element)?;
        let is_member = other.is_some();
        counts.extend(other.map(|other| (count, other)));
        Ok(is_member)
    }))?;
    if !is_included {
        return Ok(Value::Bool(false));
    }
    for (count, other) in counts {
        if integer(count)? > integer(&other)? {
            return Ok(Value::Bool(false));
        }
    }
    Ok(Value::Bool(true))
}

pub(super) fn sub_bag(bag: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let elements = eval_fn(bag, env, defs)?
        .into_iter()
        .map(|(element, count)| match integer(&count)? {
            count if count >= 1 => Ok((element, count)),
            count => Err(EvalError::domain_error(format!(
                "the argument of SubBag is not a bag: it has a count of {count}"
            ))),
        })
        .collect::<Result<Vec<_>>>()?;
    let max = crate::eval::enum_caps().subbag;
    let copies = elements
        .iter()
        .fold(0i64, |copies, (_, count)| copies.saturating_add(*count));
    if copies > max as i64 {
        return Err(EvalError::domain_error(format!(
            "SubBag of bag with more than {max} total copies is too large"
        )));
    }
    let mut bags = BTreeSet::new();
    enumerate_subbags(&elements, 0, BTreeMap::new(), &mut bags);
    Ok(Value::set(bags))
}

/// The value of the `LAMBDA` `operator`, which the parser writes for the name of an
/// operator too, at `element`.
fn image(operator: &Expr, element: Value, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let Expr::Lambda(params, body) = operator else {
        return Err(EvalError::domain_error(
            "the first argument of BagOfAll must be an operator name or a LAMBDA expression",
        ));
    };
    let [param] = params.as_slice() else {
        return Err(EvalError::domain_error(
            "BagOfAll expects a single-argument lambda",
        ));
    };
    let shadowed = env.insert(param.clone(), element);
    let image = eval(body, env, defs);
    match shadowed {
        Some(value) => env.insert(param.clone(), value),
        None => env.remove(param),
    };
    image
}

/// The bag with each element of `entries` as often as its counts there add up to, by the
/// order of the values.
fn added_up(entries: impl IntoIterator<Item = (Value, Value)>) -> Result<Counts> {
    let mut counts = Counts::new();
    for (element, count) in entries {
        match counts.entry(element) {
            Entry::Vacant(place) => {
                place.insert(count);
            }
            Entry::Occupied(mut place) => {
                let total = sum(integer(place.get())?, integer(&count)?)?;
                place.insert(Value::Int(total));
            }
        }
    }
    Ok(counts)
}

/// [`added_up`] with each element looked up as TLC does, which can be an error.
fn looked_up(entries: Vec<(Value, Value)>) -> Result<Counts> {
    entries
        .into_iter()
        .try_fold(Counts::new(), |mut counts, (element, count)| {
            let total = match entry_at(&counts, &element)? {
                Some(before) => Value::Int(sum(integer(before)?, integer(&count)?)?),
                None => count,
            };
            counts.insert(element, total);
            Ok(counts)
        })
}

pub(super) fn bag_of_all(
    operator: &Expr,
    bag: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let images = eval_fn(bag, env, defs)?
        .into_iter()
        .map(|(element, count)| Ok((image(operator, element, env, defs)?, count)))
        .collect::<Result<Vec<_>>>()?;
    let counts = if images.iter().all(|(image, _)| is_atom(image)) {
        added_up(images)?
    } else {
        let (counts, undecided) = noted_by(|| added_up(images.iter().cloned()));
        if undecided.is_some() {
            return looked_up(images).map(Value::func);
        }
        counts?
    };
    domain_is_comparable(&counts)?;
    Ok(Value::func(counts))
}

pub(super) fn bag_cardinality(bag: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    eval_fn(bag, env, defs)?
        .values()
        .try_fold(0, |copies, count| sum(copies, integer(count)?))
        .map(Value::Int)
}
