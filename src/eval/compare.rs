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

/// `value \in set` for an enumerated set. On a miss, the members a search of the
/// set compares `value` with (its first and last members and the two around
/// `value`) are checked for kinds TLC cannot compare.
pub(crate) fn set_contains(set: &Arc<BTreeSet<Value>>, value: &Value) -> Result<bool> {
    if super::bounded_integers::contains_member(set, value) {
        return Ok(true);
    }
    let below = set.range::<Value, _>(..value).next_back();
    let above = set
        .range::<Value, _>((Bound::Excluded(value), Bound::Unbounded))
        .next();
    let probes = [set.first(), below, above, set.last()];
    match probes
        .into_iter()
        .flatten()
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

/// TLC's error for `value \in` a set of kind `set_kind` (`SUBSET S`, `[S -> T]`,
/// `Seq(S)`, a record set), whose members `value` cannot be compared with.
pub(crate) fn not_a_member_kind(value: &Value, set_kind: &str) -> EvalError {
    EvalError::incomparable(format!(
        "Attempted to check if the value: {} is an element of {set_kind}.",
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
    left.iter()
        .zip(right.iter())
        .find(|(l, r)| l != r)
        .and_then(|(l, r)| mismatch(l, r))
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

fn function_entries(value: &Value) -> Box<dyn Iterator<Item = (Value, &Value)> + '_> {
    match value {
        Value::Fn(f) => Box::new(f.iter().map(|(k, v)| (k.clone(), v))),
        Value::Record(r) => Box::new(r.iter().map(|(k, v)| (Value::Str(k.clone()), v))),
        Value::Tuple(t) => Box::new(
            t.iter()
                .enumerate()
                .map(|(i, v)| (Value::Int(i as i64 + 1), v)),
        ),
        _ => Box::new(std::iter::empty()),
    }
}

fn function_len(value: &Value) -> usize {
    match value {
        Value::Fn(f) => f.len(),
        Value::Record(r) => r.len(),
        Value::Tuple(t) => t.len(),
        _ => 0,
    }
}

fn functions_mismatch(left: &Value, right: &Value) -> Option<String> {
    if function_len(left) != function_len(right) {
        return None;
    }
    for ((lk, lv), (rk, rv)) in function_entries(left).zip(function_entries(right)) {
        if lk != rk {
            return mismatch(&lk, &rk);
        }
        if lv != rv {
            return mismatch(lv, rv);
        }
    }
    None
}
