//! Comparison of values of different kinds, as TLC decides it.
//!
//! TLC compares an integer only with an integer, a string only with a string, a
//! boolean only with a boolean, a set only with a set and a function (tuple,
//! record or function) only with a function; any other pair is an error, except
//! that a model value compares unequal with anything.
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

use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::ops::Bound;
use std::sync::Arc;

use super::error::{EvalError, Result};
use crate::ast::{IntDomain, TuplePattern, Unmatched, Value};
use crate::checker::format_value_capped;

/// What a comparison of values of different kinds evaluates to.
#[derive(Clone)]
pub(crate) enum OnMismatch {
    /// TLC's error.
    Error,
    /// FALSE: the scenario matcher tests each step against every successor, and
    /// the inference engine tests every candidate value of a variable against the
    /// whole predicate, so `y = "a" \/ y = <<>>` compares `<<>>` with `"a"`, which
    /// TLC, assigning `y` in each disjunct, never does.
    False,
}

thread_local! {
    static ON_MISMATCH: RefCell<OnMismatch> = const { RefCell::new(OnMismatch::Error) };
    static OPERAND_ERRORS: Cell<u64> = const { Cell::new(0) };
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

fn mismatch_is_false() -> bool {
    ON_MISMATCH.with(|cell| matches!(&*cell.borrow(), OnMismatch::False))
}

/// `left = right` as the `=` operator evaluates it in the current mode.
pub(crate) fn operands_equal(left: &Value, right: &Value) -> Result<bool> {
    lenient(values_equal(left, right))
}

fn lenient(result: Result<bool>) -> Result<bool> {
    match result {
        Err(EvalError::Incomparable { .. }) if mismatch_is_false() => Ok(false),
        other => other,
    }
}

/// The result of evaluating an operand of a membership test, such as the set of
/// `x \in F[k]`: TLC's error from it stays an error in every mode.
pub(crate) fn operand<T>(result: Result<T>) -> Result<T> {
    if let Err(EvalError::Incomparable { .. }) = &result {
        OPERAND_ERRORS.with(|count| count.set(count.get() + 1));
    }
    result
}

/// How many TLC errors from evaluating an operand have been raised so far.
pub(crate) fn operand_errors() -> u64 {
    OPERAND_ERRORS.with(Cell::get)
}

/// The membership test `test`, with TLC's error for an element it cannot compare
/// with the members turned into FALSE where the current mode says so, unless the
/// error came from evaluating an operand.
pub(crate) fn lenient_membership(test: impl FnOnce() -> Result<bool>) -> Result<bool> {
    let before = OPERAND_ERRORS.with(Cell::get);
    let result = test();
    if OPERAND_ERRORS.with(Cell::get) != before {
        return result;
    }
    lenient(result)
}

/// `left = right`, or TLC's error when it cannot compare them.
pub(crate) fn values_equal(left: &Value, right: &Value) -> Result<bool> {
    if left == right {
        return Ok(true);
    }
    match mismatch(left, right, true) {
        Some(message) => Err(EvalError::incomparable(message)),
        None => Ok(false),
    }
}

/// Whether some tuple of the shape `pattern` equals a value, decided as `=` decides it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum TupleMatch {
    Equal,
    Different,
    Incomparable,
}

fn tuple_match(value: &Value, pattern: &TuplePattern) -> TupleMatch {
    let TuplePattern::Tuple(parts) = pattern else {
        return TupleMatch::Equal;
    };
    match value {
        Value::Tuple(elements) if elements.len() != parts.len() => TupleMatch::Different,
        Value::Tuple(elements) => elements
            .iter()
            .zip(parts)
            .map(|(element, part)| tuple_match(element, part))
            .fold(TupleMatch::Equal, |whole, part| match (whole, part) {
                (TupleMatch::Different, _) | (_, TupleMatch::Different) => TupleMatch::Different,
                (TupleMatch::Equal, TupleMatch::Equal) => TupleMatch::Equal,
                _ => TupleMatch::Incomparable,
            }),
        other => {
            let positions = (1..=parts.len() as i64).map(Value::Int).collect();
            match mismatch(other, &Value::tuple(positions), false) {
                Some(_) => TupleMatch::Incomparable,
                None => TupleMatch::Different,
            }
        }
    }
}

/// `value`, a member of the set a tuple of names `pattern` is bound over, equals
/// a tuple of that shape. A value `=` cannot compare with one is TLC's error, and
/// so is any other value where the binding expression gives the names no value.
pub(crate) fn matches_tuple(
    value: &Value,
    pattern: &TuplePattern,
    unmatched: Unmatched,
) -> Result<bool> {
    match (tuple_match(value, pattern), unmatched) {
        (TupleMatch::Equal, _) => Ok(true),
        (TupleMatch::Different, Unmatched::Skipped) => Ok(false),
        (TupleMatch::Incomparable, Unmatched::Skipped) => {
            lenient(Err(EvalError::incomparable(format!(
                "Attempted to check if the value: {} is a tuple of the form {pattern}",
                format_value_capped(value)
            ))))
        }
        (_, Unmatched::Unspecified) => Err(EvalError::domain_error(format!(
            "the value {} is not a tuple of the form {pattern}, so the names bound to it have no value",
            format_value_capped(value)
        ))),
    }
}

/// `value \in set` for an enumerated set. On a miss, TLC's error only when
/// `value` cannot be compared with any member: a member it is unequal to decides
/// FALSE, whatever order the members are searched in. The bounded `Nat` and
/// `Int` of the run are tested as the infinite sets they stand for.
pub(crate) fn set_contains(set: &Arc<BTreeSet<Value>>, value: &Value) -> Result<bool> {
    if let Some(domain) = super::bounded_integers::unbounded_domain(set) {
        return infinite_set_contains(domain, value);
    }
    if set.contains(value) {
        return Ok(true);
    }
    let below = set.range::<Value, _>(..value).next_back();
    let above = set
        .range::<Value, _>((Bound::Excluded(value), Bound::Unbounded))
        .next();
    if below
        .into_iter()
        .chain(above)
        .any(|member| mismatch(member, value, false).is_none())
    {
        return Ok(false);
    }
    if set
        .iter()
        .any(|member| mismatch(member, value, false).is_none())
    {
        return Ok(false);
    }
    match set.first().and_then(|member| mismatch(member, value, true)) {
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

/// TLC's error when no order of comparing the parts of `left` and `right` finds
/// them unequal, given `left != right`; `None` when they are unequal. Without
/// `describe` the error is an empty message, so a search over many pairs formats
/// only the one it reports.
fn mismatch(left: &Value, right: &Value, describe: bool) -> Option<String> {
    let shown = |value: &Value| match value {
        Value::Bool(true) => "TRUE".to_string(),
        Value::Bool(false) => "FALSE".to_string(),
        other => format_value_capped(other),
    };
    let report = |text: &dyn Fn() -> String| Some(if describe { text() } else { String::new() });
    match (left, right) {
        (Value::Model(_), _) | (_, Value::Model(_)) => None,
        (Value::Bool(_), Value::Bool(_))
        | (Value::Int(_), Value::Int(_))
        | (Value::Str(_), Value::Str(_)) => None,
        (Value::Bool(_), _) => report(&|| {
            format!(
                "Attempted to compare equality of boolean {} with non-boolean: {}",
                shown(left),
                shown(right)
            )
        }),
        (Value::Int(_), _) => report(&|| {
            format!(
                "Attempted to check equality of integer {} with non-integer: {}",
                shown(left),
                shown(right)
            )
        }),
        (Value::Str(_), _) => report(&|| {
            format!(
                "Attempted to check equality of string {} with non-string: {}",
                shown(left),
                shown(right)
            )
        }),
        (Value::Set(l), Value::Set(r)) => sets_mismatch(l, r, describe),
        (Value::Set(_) | Value::IntSet(_), Value::Set(_) | Value::IntSet(_)) => None,
        (Value::Set(_) | Value::IntSet(_), _) => report(&|| {
            format!(
                "Attempted to check equality of the set {} with the value: {}",
                shown(left),
                shown(right)
            )
        }),
        (
            Value::Tuple(_) | Value::Fn(_) | Value::Record(_),
            Value::Tuple(_) | Value::Fn(_) | Value::Record(_),
        ) => functions_mismatch(left, right, describe),
        (Value::Record(_), _) => report(&|| {
            format!(
                "Attempted to check equality of record: {} with non-record {}",
                shown(left),
                shown(right)
            )
        }),
        (Value::Tuple(_) | Value::Fn(_), _) => report(&|| {
            format!(
                "Attempted to check equality of the function {} with the value: {}",
                shown(left),
                shown(right)
            )
        }),
    }
}

/// A kind of value, as far as it decides how TLC compares two values.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Bool,
    Int,
    Str,
    Model,
    Set,
    Function,
}

const KINDS: [Kind; 6] = [
    Kind::Bool,
    Kind::Int,
    Kind::Str,
    Kind::Model,
    Kind::Set,
    Kind::Function,
];

fn kind(value: &Value) -> Kind {
    match value {
        Value::Bool(_) => Kind::Bool,
        Value::Int(_) => Kind::Int,
        Value::Str(_) => Kind::Str,
        Value::Model(_) => Kind::Model,
        Value::Set(_) | Value::IntSet(_) => Kind::Set,
        Value::Tuple(_) | Value::Fn(_) | Value::Record(_) => Kind::Function,
    }
}

/// How two different values of these kinds compare: `Some(true)` an error,
/// `Some(false)` unequal, `None` decided by the values.
fn kinds_incomparable(left: Kind, right: Kind) -> Option<bool> {
    match (left, right) {
        (Kind::Model, _) | (_, Kind::Model) => Some(false),
        (Kind::Bool, Kind::Bool) | (Kind::Int, Kind::Int) | (Kind::Str, Kind::Str) => Some(false),
        (Kind::Set, Kind::Set) | (Kind::Function, Kind::Function) => None,
        _ => Some(true),
    }
}

fn sets_mismatch(
    left: &BTreeSet<Value>,
    right: &BTreeSet<Value>,
    describe: bool,
) -> Option<String> {
    if left.len() != right.len() {
        return None;
    }
    let left_only: Vec<&Value> = left.difference(right).collect();
    let right_only: Vec<&Value> = right.difference(left).collect();
    let present = |values: &[&Value], wanted: Kind| values.iter().any(|v| kind(v) == wanted);
    for left_kind in KINDS.into_iter().filter(|k| present(&left_only, *k)) {
        for right_kind in KINDS.into_iter().filter(|k| present(&right_only, *k)) {
            match kinds_incomparable(left_kind, right_kind) {
                Some(true) => {}
                Some(false) => return None,
                None => {
                    for l in left_only.iter().filter(|v| kind(v) == left_kind) {
                        for r in right_only.iter().filter(|v| kind(v) == right_kind) {
                            mismatch(l, r, false)?;
                        }
                    }
                }
            }
        }
    }
    mismatch(left_only.first()?, right_only.first()?, describe)
}

pub(crate) fn set_values_equal(left: &BTreeSet<Value>, right: &BTreeSet<Value>) -> Result<bool> {
    if left == right {
        return Ok(true);
    }
    match sets_mismatch(left, right, true) {
        Some(message) => Err(EvalError::incomparable(message)),
        None => Ok(false),
    }
}

/// TLC's error for the first differing pair when every differing pair gives it.
fn every_difference_mismatches<'a>(
    pairs: impl Iterator<Item = (&'a Value, &'a Value)>,
    describe: bool,
) -> Option<String> {
    let mut first = None;
    for (l, r) in pairs.filter(|(l, r)| l != r) {
        mismatch(l, r, false)?;
        first.get_or_insert((l, r));
    }
    first.and_then(|(l, r)| mismatch(l, r, describe))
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

fn functions_mismatch(left: &Value, right: &Value, describe: bool) -> Option<String> {
    match (left, right) {
        (Value::Tuple(l), Value::Tuple(r)) => {
            if l.len() != r.len() {
                return None;
            }
            every_difference_mismatches(l.iter().zip(r.iter()), describe)
        }
        (Value::Record(l), Value::Record(r)) => {
            if !l.keys().eq(r.keys()) {
                return None;
            }
            every_difference_mismatches(l.values().zip(r.values()), describe)
        }
        _ => {
            let (l, r) = (function_entries(left), function_entries(right));
            if l.len() != r.len() {
                return None;
            }
            if l.iter().map(|(k, _)| k).eq(r.iter().map(|(k, _)| k)) {
                return every_difference_mismatches(
                    l.iter().zip(&r).map(|((_, lv), (_, rv))| (*lv, *rv)),
                    describe,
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
            sets_mismatch(&only_in(&l, &r), &only_in(&r, &l), describe)
        }
    }
}
