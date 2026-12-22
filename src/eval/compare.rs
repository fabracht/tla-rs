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

use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::ops::Bound;

use super::error::{EvalError, Result};
use super::helpers::is_membership_error;
use super::infinite_sets::{functions_equal, sets_equal, undecided};
use crate::ast::{IntDomain, Value};
use crate::checker::{format_value, format_value_capped};
use crate::lazy_value::{noted_by, take_undecided};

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

/// Whether comparisons of values of different kinds evaluate to FALSE here.
pub(crate) fn mismatch_is_false() -> bool {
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
    match (left, right) {
        (Value::LazySet(_), other) | (other, Value::LazySet(_)) if kind(other) == Kind::Set => {
            return sets_equal(left, right);
        }
        (Value::LazyFn(_), other) | (other, Value::LazyFn(_)) if other.is_function() => {
            return functions_equal(left, right);
        }
        _ => {}
    }
    if left == right {
        return Ok(true);
    }
    if let Some(infinite) = take_undecided() {
        return parts_equal(left, right)
            .unwrap_or_else(|| Err(undecided("an equality", &infinite)));
    }
    match mismatch(left, right, true) {
        Some(message) => Err(EvalError::incomparable(message)),
        None => Ok(false),
    }
}

/// `left = right` part by part, for two sequences of the same length or records
/// with the same fields.
fn parts_equal(left: &Value, right: &Value) -> Option<Result<bool>> {
    let equal = |(left, right): (&Value, &Value)| values_equal(left, right);
    match (left, right) {
        (Value::Tuple(l), Value::Tuple(r)) if l.len() == r.len() => {
            Some(every_part_contained(l.iter().zip(r.iter()).map(equal)))
        }
        (Value::Record(l), Value::Record(r)) if l.keys().eq(r.keys()) => {
            Some(every_part_contained(l.values().zip(r.values()).map(equal)))
        }
        _ => None,
    }
}

/// `value \in set` for an enumerated set. On a miss, TLC's error only when
/// `value` cannot be compared with any member: a member it is unequal to decides
/// FALSE, whatever order the members are searched in.
pub(crate) fn set_contains(set: &BTreeSet<Value>, value: &Value) -> Result<bool> {
    let (contained, undecided) = noted_by(|| set.contains(value));
    if contained {
        return Ok(true);
    }
    if undecided.is_some() {
        return equals_a_member(set, value);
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

/// `value \in set` when the order of the values does not find a value held by its
/// parts, or among such members: `value` is compared with each member. Of the
/// comparisons that decide nothing, an undecided one is reported before one TLC
/// cannot make, which a member that is unequal settles.
fn equals_a_member(set: &BTreeSet<Value>, value: &Value) -> Result<bool> {
    let (mut undecided, mut incomparable, mut unequal) = (None, None, false);
    for member in set {
        match values_equal(member, value) {
            Ok(true) => return Ok(true),
            Ok(false) => unequal = true,
            Err(error @ EvalError::Undecided { .. }) => {
                undecided.get_or_insert(error);
            }
            Err(error @ EvalError::Incomparable { .. }) => {
                incomparable.get_or_insert(error);
            }
            Err(error) => return Err(error),
        }
    }
    match undecided.or(incomparable.filter(|_| !unequal)) {
        Some(error) => Err(error),
        None => Ok(false),
    }
}

/// `value \in set` for the value `set` of a set.
pub(crate) fn value_contains(set: &Value, value: &Value) -> Result<bool> {
    match (set, value) {
        (Value::Set(elements), _) => set_contains(elements, value),
        (Value::IntSet(domain), _) => infinite_set_contains(*domain, value),
        (Value::InfiniteSet(set), Value::Int(n)) => Ok(set.contains_integer(*n)),
        (Value::InfiniteSet(set), _) if !set.others().is_empty() => {
            set_contains(set.others(), value)
        }
        (Value::InfiniteSet(_), Value::Model(_)) => Ok(false),
        (Value::InfiniteSet(_), _) => Err(not_in_infinite_set(value, &format_value(set))),
        (Value::LazySet(set), _) => super::infinite_sets::contains(set, value),
        _ => Err(EvalError::type_mismatch("Set", set.clone())),
    }
}

/// Whether every part of a value is in its set, as `[a : S, b : T]`, `[D -> R]`,
/// `S \X T`, `SUBSET S` and `Seq(S)` decide membership: a part definitely outside
/// its set decides FALSE, whatever order TLC checks the parts in; otherwise the
/// first part TLC cannot compare, or whose membership is undecided, gives its error.
pub(crate) fn every_part_contained(parts: impl IntoIterator<Item = Result<bool>>) -> Result<bool> {
    let mut unsettled = None;
    for part in parts {
        match part {
            Ok(true) => {}
            Ok(false) => return Ok(false),
            Err(error) if is_membership_error(&error) => {
                unsettled.get_or_insert(error);
            }
            Err(error) => return Err(error),
        }
    }
    unsettled.map_or(Ok(true), Err)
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
        return Err(not_in_infinite_set(value, domain.name()));
    }
    Ok(domain.contains(value))
}

fn not_in_infinite_set(value: &Value, set: &str) -> EvalError {
    EvalError::incomparable(format!(
        "Attempted to check if the value: {} is an element of {set}.",
        format_value_capped(value)
    ))
}

/// A set whose members are all of one kind, which TLC tests membership in without
/// comparing values.
#[derive(Clone, Copy)]
pub(crate) enum MembersKind {
    Subsets,
    Sequences,
    Records,
    Functions,
    Tuples,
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
        MembersKind::Tuples => {
            format!("Attempted to check if non-tuple {shown} is in the set of tuples")
        }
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
        (
            Value::Set(_) | Value::IntSet(_) | Value::InfiniteSet(_) | Value::LazySet(_),
            Value::Set(_) | Value::IntSet(_) | Value::InfiniteSet(_) | Value::LazySet(_),
        ) => None,
        (Value::Set(_) | Value::IntSet(_) | Value::InfiniteSet(_) | Value::LazySet(_), _) => {
            report(&|| {
                format!(
                    "Attempted to check equality of the set {} with the value: {}",
                    shown(left),
                    shown(right)
                )
            })
        }
        (Value::LazyFn(_), other) | (other, Value::LazyFn(_)) if other.is_function() => None,
        (Value::Record(_), Value::Record(_)) => functions_mismatch(left, right, describe),
        (Value::Record(_), Value::Tuple(t)) if t.is_empty() => None,
        (Value::Record(_), _) => report(&|| {
            format!(
                "Attempted to check equality of record: {} with non-record {}",
                shown(left),
                shown(right)
            )
        }),
        (Value::Tuple(_) | Value::Fn(_), Value::Tuple(_) | Value::Fn(_) | Value::Record(_)) => {
            functions_mismatch(left, right, describe)
        }
        (Value::Tuple(_) | Value::Fn(_) | Value::LazyFn(_), _) => report(&|| {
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
    Record,
}

const KINDS: [Kind; 7] = [
    Kind::Bool,
    Kind::Int,
    Kind::Str,
    Kind::Model,
    Kind::Set,
    Kind::Function,
    Kind::Record,
];

fn kind(value: &Value) -> Kind {
    match value {
        Value::Bool(_) => Kind::Bool,
        Value::Int(_) => Kind::Int,
        Value::Str(_) => Kind::Str,
        Value::Model(_) => Kind::Model,
        Value::Set(_) | Value::IntSet(_) | Value::InfiniteSet(_) | Value::LazySet(_) => Kind::Set,
        Value::Tuple(_) | Value::Fn(_) | Value::LazyFn(_) => Kind::Function,
        Value::Record(_) => Kind::Record,
    }
}

/// How two different values of these kinds compare: `Some(true)` an error,
/// `Some(false)` unequal, `None` decided by the values.
fn kinds_incomparable(left: Kind, right: Kind) -> Option<bool> {
    match (left, right) {
        (Kind::Model, _) | (_, Kind::Model) => Some(false),
        (Kind::Bool, Kind::Bool) | (Kind::Int, Kind::Int) | (Kind::Str, Kind::Str) => Some(false),
        (Kind::Set, Kind::Set)
        | (Kind::Record, Kind::Record | Kind::Function)
        | (Kind::Function, Kind::Function | Kind::Record) => None,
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
