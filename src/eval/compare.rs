//! Comparison of values of different kinds, as TLC decides it.
//!
//! TLC compares an integer only with an integer, a string only with a string, a
//! boolean only with a boolean, a set only with a set and a function (tuple,
//! record or function) only with a function; any other pair is an error, except
//! that a model value compares unequal with anything. Two sets of the same size,
//! two functions of the same domain size and two records with the same fields
//! compare element by element, and the first pair that differs decides: an error
//! if its kinds cannot be compared, unequal otherwise. A record compares only with
//! a record or the empty sequence.
//!
//! TLC pairs set members and function domains in its own order: model values
//! first, sets and functions by size first, strings by their first use in the
//! run. That last order is not known here, so where which pair comes first would
//! depend on the order of two different strings (or two different model values),
//! the comparison is unequal unless every candidate pair gives the error: such a
//! comparison may miss an error TLC reports, never report one TLC does not.
//!
//! Values equal under `==` are equal in TLC too, so the kinds are only looked at
//! once `==` has said the values differ.

use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::ops::Bound;
use std::sync::Arc;

use super::error::{EvalError, Result};
use crate::ast::{Expr, IntDomain, Value};
use crate::checker::format_value_capped;

/// What a comparison of values of different kinds evaluates to.
#[derive(Clone)]
pub(crate) enum OnMismatch {
    /// TLC's error.
    Error,
    /// FALSE: the scenario matcher tests each step against every successor, which
    /// TLC never does.
    False,
    /// FALSE when an operand is one of `names` (primed when `primed`), the error
    /// otherwise. The inference engine tests every candidate value of a variable
    /// against the whole predicate, so `y = "a" \/ y = <<>>` compares `<<>>` with
    /// `"a"`, which TLC, assigning `y` in each disjunct, never does.
    FalseForVariables { names: Vec<Arc<str>>, primed: bool },
}

thread_local! {
    static ON_MISMATCH: RefCell<OnMismatch> = const { RefCell::new(OnMismatch::Error) };
}

struct RestoreOnMismatch(Option<OnMismatch>);

impl Drop for RestoreOnMismatch {
    fn drop(&mut self) {
        if let Some(previous) = self.0.take() {
            ON_MISMATCH.with(|cell| *cell.borrow_mut() = previous);
        }
    }
}

/// Runs `body` with comparisons of values of different kinds evaluating as `mode` says.
pub(crate) fn with_on_mismatch<T>(mode: OnMismatch, body: impl FnOnce() -> T) -> T {
    let previous = ON_MISMATCH.with(|cell| cell.replace(mode));
    let restore = RestoreOnMismatch(Some(previous));
    let result = body();
    drop(restore);
    result
}

fn mismatch_is_false(operands: &[&Expr]) -> bool {
    ON_MISMATCH.with(|cell| match &*cell.borrow() {
        OnMismatch::Error => false,
        OnMismatch::False => true,
        OnMismatch::FalseForVariables { names, primed } => {
            operands.iter().any(|operand| match operand {
                Expr::Var(name) if !primed => names.contains(name),
                Expr::Prime(name) if *primed => names.contains(name),
                _ => false,
            })
        }
    })
}

/// `l = r` for the values `lv` of `l` and `rv` of `r`.
pub(crate) fn operands_equal(l: &Expr, r: &Expr, lv: &Value, rv: &Value) -> Result<bool> {
    match values_equal(lv, rv) {
        Err(EvalError::Incomparable { .. }) if mismatch_is_false(&[l, r]) => Ok(false),
        other => other,
    }
}

/// The result of `elem \in S` (`membership`), with TLC's error for an element
/// that cannot be compared with the members turned into FALSE where the current
/// mode says so.
pub(crate) fn membership_of_operand(elem: &Expr, membership: Result<bool>) -> Result<bool> {
    match membership {
        Err(EvalError::Incomparable { .. }) if mismatch_is_false(&[elem]) => Ok(false),
        other => other,
    }
}

/// `left = right`, or TLC's error when it cannot compare them.
pub(crate) fn values_equal(left: &Value, right: &Value) -> Result<bool> {
    if left == right {
        return Ok(true);
    }
    match mismatch(left, right) {
        Some(message) => Err(EvalError::incomparable(message)),
        None => Ok(false),
    }
}

/// `value \in set` for an enumerated set. On a miss, the members a search of the
/// set compares `value` with (its first and last members and the two around
/// `value`) are checked for kinds TLC cannot compare.
pub(crate) fn set_contains(set: &Arc<BTreeSet<Value>>, value: &Value) -> Result<bool> {
    if super::bounded_integers::contains_member(set, value) {
        return Ok(true);
    }
    let (Some(first), Some(last)) = (set.first(), set.last()) else {
        return Ok(false);
    };
    let kind = std::mem::discriminant(value);
    let one_kind = std::mem::discriminant(first) == kind && std::mem::discriminant(last) == kind;
    let scalar = matches!(value, Value::Bool(_) | Value::Int(_) | Value::Str(_));
    if one_kind && scalar {
        return Ok(false);
    }
    let ends = (!one_kind).then_some([first, last]).into_iter().flatten();
    let below = set.range::<Value, _>(..value).next_back();
    let above = set
        .range::<Value, _>((Bound::Excluded(value), Bound::Unbounded))
        .next();
    match ends
        .chain(below)
        .chain(above)
        .find_map(|member| mismatch(member, value))
    {
        Some(message) => Err(EvalError::incomparable(message)),
        None => Ok(false),
    }
}

/// `value \in Nat`, `Int` or `STRING`: TLC errors for a value of another kind
/// that is not a model value.
pub(crate) fn infinite_set_contains(domain: IntDomain, value: &Value) -> Result<bool> {
    let comparable = matches!(
        (domain, value),
        (_, Value::Model(_))
            | (IntDomain::Nat | IntDomain::Int, Value::Int(_))
            | (IntDomain::String, Value::Str(_))
    );
    if !comparable {
        return Err(EvalError::incomparable(format!(
            "Attempted to check if the value: {} is an element of {}.",
            format_value_capped(value),
            domain.name()
        )));
    }
    Ok(domain.contains(value))
}

/// A set whose members are all of one kind, which TLC tests membership in without
/// comparing values.
#[derive(Clone, Copy)]
pub(crate) enum MembersKind {
    Subsets,
    Sequences,
    Records,
    Functions,
}

/// TLC's error for `value \in` a set whose members are all of a kind `value` is not.
pub(crate) fn not_a_member_kind(value: &Value, members: MembersKind) -> EvalError {
    let shown = format_value_capped(value);
    EvalError::incomparable(match members {
        MembersKind::Subsets => {
            format!("Attempted to check if the non-enumerable value {shown} is element of a SUBSET")
        }
        MembersKind::Sequences => {
            format!("Attempted to check if the value: {shown} is an element of a Seq.")
        }
        MembersKind::Records => {
            format!("Attempted to check if non-record {shown} is in the set of records")
        }
        MembersKind::Functions => format!(
            "Attempted to check if {shown} which is not a TLC function value, is in the set of functions"
        ),
    })
}

/// TLC's error for `value \in lo..hi` when `value` is not an integer.
pub(crate) fn not_in_interval(value: &Value, lo: i64, hi: i64) -> EvalError {
    EvalError::incomparable(format!(
        "Attempted to check if the value: {} is in the integer interval {lo}..{hi}",
        format_value_capped(value)
    ))
}

/// TLC's error for the first pair of `left` and `right` it would compare and
/// cannot, when `left != right`; `None` when it finds them unequal first.
fn mismatch(left: &Value, right: &Value) -> Option<String> {
    let shown = |value: &Value| match value {
        Value::Bool(true) => "TRUE".to_string(),
        Value::Bool(false) => "FALSE".to_string(),
        other => format_value_capped(other),
    };
    match (left, right) {
        (Value::Model(_), _) | (_, Value::Model(_)) => None,
        (Value::Bool(_), Value::Bool(_))
        | (Value::Int(_), Value::Int(_))
        | (Value::Str(_), Value::Str(_)) => None,
        (Value::Bool(_), _) => Some(format!(
            "Attempted to compare equality of boolean {} with non-boolean: {}",
            shown(left),
            shown(right)
        )),
        (Value::Int(_), _) => Some(format!(
            "Attempted to check equality of integer {} with non-integer: {}",
            shown(left),
            shown(right)
        )),
        (Value::Str(_), _) => Some(format!(
            "Attempted to check equality of string {} with non-string: {}",
            shown(left),
            shown(right)
        )),
        (Value::Set(l), Value::Set(r)) => sets_mismatch(l, r),
        (Value::Set(_) | Value::IntSet(_), Value::Set(_) | Value::IntSet(_)) => None,
        (Value::Set(_) | Value::IntSet(_), _) => Some(format!(
            "Attempted to check equality of the set {} with the value: {}",
            shown(left),
            shown(right)
        )),
        (Value::Record(_), Value::Record(_)) => functions_mismatch(left, right),
        (Value::Record(_), Value::Tuple(t)) if t.is_empty() => None,
        (Value::Record(_), _) => Some(format!(
            "Attempted to check equality of record: {} with non-record {}",
            shown(left),
            shown(right)
        )),
        (Value::Tuple(_) | Value::Fn(_), Value::Tuple(_) | Value::Fn(_) | Value::Record(_)) => {
            functions_mismatch(left, right)
        }
        (Value::Tuple(_) | Value::Fn(_), _) => Some(format!(
            "Attempted to check equality of the function {} with the value: {}",
            shown(left),
            shown(right)
        )),
    }
}

fn sets_mismatch(left: &BTreeSet<Value>, right: &BTreeSet<Value>) -> Option<String> {
    if left.len() != right.len() {
        return None;
    }
    if let Some(message) = every_pair_mismatches(left.iter(), right.iter()) {
        return Some(message);
    }
    if one_scalar_kind(left.iter().chain(right.iter())) {
        return None;
    }
    let ambiguous = Cell::new(false);
    let (l, r) = (
        tlc_sorted(left.iter(), &ambiguous),
        tlc_sorted(right.iter(), &ambiguous),
    );
    if ambiguous.get() {
        return None;
    }
    first_difference(l.into_iter(), r.into_iter())
}

pub(crate) fn set_values_equal(left: &BTreeSet<Value>, right: &BTreeSet<Value>) -> Result<bool> {
    if left == right {
        return Ok(true);
    }
    match sets_mismatch(left, right) {
        Some(message) => Err(EvalError::incomparable(message)),
        None => Ok(false),
    }
}

fn first_difference<'a>(
    left: impl Iterator<Item = &'a Value>,
    right: impl Iterator<Item = &'a Value>,
) -> Option<String> {
    left.zip(right)
        .find(|(l, r)| l != r)
        .and_then(|(l, r)| mismatch(l, r))
}

/// The kinds TLC compares only with each other, whatever the values.
#[derive(PartialEq, Eq)]
enum KindGroup {
    Bool,
    Int,
    Str,
    Set,
    Function,
    Model,
}

fn kind_group(value: &Value) -> KindGroup {
    match value {
        Value::Bool(_) => KindGroup::Bool,
        Value::Int(_) => KindGroup::Int,
        Value::Str(_) => KindGroup::Str,
        Value::Model(_) => KindGroup::Model,
        Value::Set(_) | Value::IntSet(_) => KindGroup::Set,
        Value::Fn(_) | Value::Record(_) | Value::Tuple(_) => KindGroup::Function,
    }
}

/// TLC's error when every member of `left` is of one kind and every member of
/// `right` of another it cannot compare with: whichever pair TLC compares first
/// fails, so the order it pairs them in does not matter.
fn every_pair_mismatches<'a>(
    mut left: impl Iterator<Item = &'a Value>,
    mut right: impl Iterator<Item = &'a Value>,
) -> Option<String> {
    let (first_left, first_right) = (left.next()?, right.next()?);
    let (lg, rg) = (kind_group(first_left), kind_group(first_right));
    let disjoint = lg != rg
        && lg != KindGroup::Model
        && rg != KindGroup::Model
        && !matches!(
            (&lg, &rg),
            (KindGroup::Function, KindGroup::Function) | (KindGroup::Set, KindGroup::Set)
        );
    if !disjoint || !left.all(|v| kind_group(v) == lg) || !right.all(|v| kind_group(v) == rg) {
        return None;
    }
    mismatch(first_left, first_right)
}

fn one_scalar_kind<'a>(mut values: impl Iterator<Item = &'a Value>) -> bool {
    let Some(first) = values.next() else {
        return true;
    };
    let group = kind_group(first);
    matches!(group, KindGroup::Bool | KindGroup::Int | KindGroup::Str)
        && values.all(|v| kind_group(v) == group)
}

/// Whether TLC may order these values differently from `Ord`: it orders model
/// values first, sets, sequences, records and functions by size first, and
/// strings by their first use in the run.
fn needs_tlc_order<'a>(mut values: impl Iterator<Item = &'a Value>) -> bool {
    values.any(|value| !matches!(value, Value::Bool(_) | Value::Int(_)))
}

fn tlc_sorted<'a>(
    values: impl Iterator<Item = &'a Value>,
    ambiguous: &Cell<bool>,
) -> Vec<&'a Value> {
    let mut sorted: Vec<&Value> = values.collect();
    if needs_tlc_order(sorted.iter().copied()) {
        sorted.sort_by(|l, r| tlc_order(l, r, ambiguous));
    }
    sorted
}

/// TLC's order: model values first; sets, sequences, records and functions by
/// size, then by their members (a function's domain before its values); booleans
/// and integers as `Ord` orders them. Two different strings, two different model
/// values, or two records with the same fields and several different values,
/// are ordered in a way TLC may not share: `ambiguous` is set when one decides.
fn tlc_order(left: &Value, right: &Value, ambiguous: &Cell<bool>) -> Ordering {
    match (left, right) {
        (Value::Model(l), Value::Model(r)) | (Value::Str(l), Value::Str(r)) => {
            if l != r {
                ambiguous.set(true);
            }
            l.cmp(r)
        }
        (Value::Model(_), _) => Ordering::Less,
        (_, Value::Model(_)) => Ordering::Greater,
        (Value::Set(l), Value::Set(r)) => l.len().cmp(&r.len()).then_with(|| {
            sequence_order(
                tlc_sorted(l.iter(), ambiguous).into_iter(),
                tlc_sorted(r.iter(), ambiguous).into_iter(),
                ambiguous,
            )
        }),
        (Value::Tuple(l), Value::Tuple(r)) => l
            .len()
            .cmp(&r.len())
            .then_with(|| sequence_order(l.iter(), r.iter(), ambiguous)),
        (Value::Record(l), Value::Record(r)) => l.len().cmp(&r.len()).then_with(|| {
            if !l.keys().eq(r.keys()) {
                ambiguous.set(true);
                return l.keys().cmp(r.keys());
            }
            let mut differing = l.values().zip(r.values()).filter(|(lv, rv)| lv != rv);
            let first = differing.next();
            if differing.next().is_some() {
                ambiguous.set(true);
            }
            first.map_or(Ordering::Equal, |(lv, rv)| tlc_order(lv, rv, ambiguous))
        }),
        (
            Value::Tuple(_) | Value::Record(_) | Value::Fn(_),
            Value::Tuple(_) | Value::Record(_) | Value::Fn(_),
        ) => {
            let (l, r) = (
                function_entries(left, ambiguous),
                function_entries(right, ambiguous),
            );
            l.len().cmp(&r.len()).then_with(|| {
                l.iter()
                    .zip(&r)
                    .map(|((lk, _), (rk, _))| tlc_order(lk, rk, ambiguous))
                    .find(|order| order.is_ne())
                    .or_else(|| {
                        l.iter()
                            .zip(&r)
                            .map(|((_, lv), (_, rv))| tlc_order(lv, rv, ambiguous))
                            .find(|order| order.is_ne())
                    })
                    .unwrap_or(Ordering::Equal)
            })
        }
        _ => left.cmp(right),
    }
}

fn sequence_order<'a>(
    left: impl Iterator<Item = &'a Value>,
    right: impl Iterator<Item = &'a Value>,
    ambiguous: &Cell<bool>,
) -> Ordering {
    left.zip(right)
        .map(|(l, r)| tlc_order(l, r, ambiguous))
        .find(|order| order.is_ne())
        .unwrap_or(Ordering::Equal)
}

/// The domain of a function in TLC's order, each element with its value.
fn function_entries<'a>(value: &'a Value, ambiguous: &Cell<bool>) -> Vec<(Value, &'a Value)> {
    let mut entries: Vec<(Value, &Value)> = match value {
        Value::Fn(f) => f.iter().map(|(k, v)| (k.clone(), v)).collect(),
        Value::Record(r) => r.iter().map(|(k, v)| (Value::Str(k.clone()), v)).collect(),
        Value::Tuple(t) => t
            .iter()
            .enumerate()
            .map(|(i, v)| (Value::Int(i as i64 + 1), v))
            .collect(),
        _ => Vec::new(),
    };
    if needs_tlc_order(entries.iter().map(|(k, _)| k)) {
        entries.sort_by(|(l, _), (r, _)| tlc_order(l, r, ambiguous));
    }
    entries
}

/// TLC compares two functions' domains in full before their values: functions
/// on different domains are unequal, whatever their values.
fn functions_mismatch(left: &Value, right: &Value) -> Option<String> {
    match (left, right) {
        (Value::Tuple(l), Value::Tuple(r)) => {
            if l.len() != r.len() {
                return None;
            }
            first_difference(l.iter(), r.iter())
        }
        (Value::Record(l), Value::Record(r)) => {
            if l.len() != r.len() || !l.keys().eq(r.keys()) {
                return None;
            }
            records_mismatch(l.values(), r.values())
        }
        _ => {
            let ambiguous = Cell::new(false);
            let (l, r) = (
                function_entries(left, &ambiguous),
                function_entries(right, &ambiguous),
            );
            if l.len() != r.len() {
                return None;
            }
            let (left_values, right_values) =
                (l.iter().map(|(_, v)| *v), r.iter().map(|(_, v)| *v));
            match l.iter().zip(&r).find(|((lk, _), (rk, _))| lk != rk) {
                None if ambiguous.get() => records_mismatch(left_values, right_values),
                None => first_difference(left_values, right_values),
                Some(_) if ambiguous.get() => {
                    every_pair_mismatches(l.iter().map(|(k, _)| k), r.iter().map(|(k, _)| k))
                }
                Some(((lk, _), (rk, _))) => mismatch(lk, rk),
            }
        }
    }
}

/// The values of two functions on the same domain, paired in an order of the
/// domain TLC may not share: TLC's error only when every differing pair gives
/// it, unequal when none does or when which pair comes first would decide.
fn records_mismatch<'a>(
    left: impl Iterator<Item = &'a Value>,
    right: impl Iterator<Item = &'a Value>,
) -> Option<String> {
    let mut first = None;
    for (l, r) in left.zip(right).filter(|(l, r)| l != r) {
        let message = mismatch(l, r)?;
        first.get_or_insert(message);
    }
    first
}
