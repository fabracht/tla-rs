//! Comparison of values of different kinds, as TLC decides it.
//!
//! TLC compares an integer only with an integer, a string only with a string, a
//! boolean only with a boolean, a set only with a set and a function (tuple,
//! record or function) only with a function; any other pair is an error, except
//! that a model value compares unequal with anything. A record compares only with
//! a record or the empty sequence.
//!
//! TLC compares the parts of two sets or functions in an order this checker does
//! not know (it orders strings by their first use in the run), and stops at the
//! first pair that differs. So the error is raised only when no order could find
//! the values unequal first: sets of different sizes, functions on different
//! domains (unless every element of one domain's difference is incomparable with
//! every element of the other's) and records with different fields are unequal;
//! two sets of the same size give the error only when every member of one's
//! difference is incomparable with every member of the other's; two functions on
//! the same domain only when every pair of differing values is. Such a comparison
//! may miss an error TLC reports, never report one TLC does not.
//!
//! Values equal under `==` are equal in TLC too, so the kinds are only looked at
//! once `==` has said the values differ.

use std::cell::RefCell;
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

/// `value \in set` for an enumerated set. On a miss, TLC's error only when
/// `value` cannot be compared with any member: a member it is unequal to decides
/// FALSE, whatever order the members are searched in.
pub(crate) fn set_contains(set: &Arc<BTreeSet<Value>>, value: &Value) -> Result<bool> {
    if super::bounded_integers::contains_member(set, value) {
        return Ok(true);
    }
    let below = set.range::<Value, _>(..value).next_back();
    let above = set
        .range::<Value, _>((Bound::Excluded(value), Bound::Unbounded))
        .next();
    if below
        .into_iter()
        .chain(above)
        .any(|member| mismatch(member, value).is_none())
    {
        return Ok(false);
    }
    let mut first = None;
    for member in set.iter() {
        match mismatch(member, value) {
            None => return Ok(false),
            Some(message) => {
                first.get_or_insert(message);
            }
        }
    }
    match first {
        Some(message) => Err(EvalError::incomparable(message)),
        None => Ok(false),
    }
}

/// Whether every part of a value is in its set, as `[a : S, b : T]`, `[D -> R]`,
/// `S \X T`, `SUBSET S` and `Seq(S)` decide membership: a part definitely outside
/// its set decides FALSE, whatever order TLC checks the parts in; otherwise the
/// first part TLC cannot compare gives its error.
pub(crate) fn every_part_contained(parts: impl IntoIterator<Item = Result<bool>>) -> Result<bool> {
    let mut incomparable = None;
    for part in parts {
        match part {
            Ok(true) => {}
            Ok(false) => return Ok(false),
            Err(error @ EvalError::Incomparable { .. }) => {
                incomparable.get_or_insert(error);
            }
            Err(error) => return Err(error),
        }
    }
    incomparable.map_or(Ok(true), Err)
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
    let mut first = None;
    for l in left.difference(right) {
        for r in right.difference(left) {
            first.get_or_insert(mismatch(l, r)?);
        }
    }
    first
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

/// TLC's error for the first differing pair when every differing pair gives it.
fn every_difference_mismatches<'a>(
    pairs: impl Iterator<Item = (&'a Value, &'a Value)>,
) -> Option<String> {
    let mut first = None;
    for (l, r) in pairs.filter(|(l, r)| l != r) {
        first.get_or_insert(mismatch(l, r)?);
    }
    first
}

/// The domain of a function, sorted, each element with its value.
fn function_entries(value: &Value) -> Vec<(Value, &Value)> {
    match value {
        Value::Fn(f) => f.iter().map(|(k, v)| (k.clone(), v)).collect(),
        Value::Record(r) => r.iter().map(|(k, v)| (Value::Str(k.clone()), v)).collect(),
        Value::Tuple(t) => t
            .iter()
            .enumerate()
            .map(|(i, v)| (Value::Int(i as i64 + 1), v))
            .collect(),
        _ => Vec::new(),
    }
}

fn functions_mismatch(left: &Value, right: &Value) -> Option<String> {
    match (left, right) {
        (Value::Tuple(l), Value::Tuple(r)) => {
            if l.len() != r.len() {
                return None;
            }
            every_difference_mismatches(l.iter().zip(r.iter()))
        }
        (Value::Record(l), Value::Record(r)) => {
            if !l.keys().eq(r.keys()) {
                return None;
            }
            every_difference_mismatches(l.values().zip(r.values()))
        }
        _ => {
            let (l, r) = (function_entries(left), function_entries(right));
            if l.len() != r.len() {
                return None;
            }
            if l.iter().map(|(k, _)| k).eq(r.iter().map(|(k, _)| k)) {
                return every_difference_mismatches(
                    l.iter().zip(&r).map(|((_, lv), (_, rv))| (*lv, *rv)),
                );
            }
            let only_in =
                |entries: &[(Value, &Value)], other: &[(Value, &Value)]| -> BTreeSet<Value> {
                    entries
                        .iter()
                        .filter(|(k, _)| other.binary_search_by(|(o, _)| o.cmp(k)).is_err())
                        .map(|(k, _)| k.clone())
                        .collect()
                };
            sets_mismatch(&only_in(&l, &r), &only_in(&r, &l))
        }
    }
}
