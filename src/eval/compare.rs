//! Comparison of values of different kinds, as TLC decides it.
//!
//! TLC compares an integer only with an integer, a string only with a string, a
//! boolean only with a boolean, a set only with a set and a function (tuple,
//! record or function) only with a function; any other pair is an error, except
//! that a model value compares unequal with anything. A model value whose name is a
//! character, an underscore and more, such as `p_1`, is typed by that character: it
//! compares only with model values of its type and with those that have none.
//!
//! So `1 = "a"` has no specified value, and neither has a comparison that depends
//! on it: that is an error too. A comparison is unequal, not an error, when a
//! difference between comparable values settles it. A tuple, record or function
//! differs from another in an element of comparable kinds, or in its domain. A set
//! differs from another when one of its members is comparable with every member of
//! the other and equal to none, or when it holds more members, all comparable with
//! each other and so different, than the other has. A value is outside a set when
//! it is comparable with every member and equal to none. A set is included in
//! another when each member is in it, looked for alone: `{1, 2} \subseteq {"a"}` is
//! TLC's error, although it is FALSE whatever `1 = "a"` is.
//!
//! TLC compares the parts in an order this checker does not know (it orders strings
//! by their first use in the run), and stops at the first pair that differs, so it
//! also reports an error when it reaches an incomparable pair before the comparable
//! difference. Two sets, functions or records it finds unequal are found unequal
//! here.
//!
//! Values equal under `==` are equal in TLC too, so the kinds are only looked at
//! once `==` has said the values differ.

use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::error::{EvalError, Result};
use super::helpers::is_membership_error;
use super::infinite_sets::{as_sequence, functions_equal, sets_equal, undecided};
use super::set_facts::{
    FEW_MEMBERS, Unlike, all_comparable, all_comparable_once_asked, all_differ,
    all_differ_once_asked, is_asked_about, was_asked,
};
use super::shape::Shape;
use crate::ast::{IntDomain, TuplePattern, Unmatched, Value};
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

/// Whether some tuple of the shape `pattern` equals a value, decided as `=` decides it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum TupleMatch {
    Equal,
    Different,
    Incomparable,
}

fn tuple_match(value: &Value, pattern: &TuplePattern) -> Result<TupleMatch> {
    let TuplePattern::Tuple(parts) = pattern else {
        return Ok(TupleMatch::Equal);
    };
    match value {
        Value::Tuple(elements) => elements_match(elements, parts),
        Value::LazyFn(function) => match as_sequence(function, parts.len())? {
            Some(elements) => elements_match(&elements, parts),
            None => Ok(TupleMatch::Different),
        },
        other => {
            let positions = (1..=parts.len() as i64).map(Value::Int).collect();
            Ok(match mismatch(other, &Value::tuple(positions), false) {
                Some(_) => TupleMatch::Incomparable,
                None => TupleMatch::Different,
            })
        }
    }
}

fn elements_match(elements: &[Value], parts: &[TuplePattern]) -> Result<TupleMatch> {
    if elements.len() != parts.len() {
        return Ok(TupleMatch::Different);
    }
    let mut whole = TupleMatch::Equal;
    for (element, part) in elements.iter().zip(parts) {
        match tuple_match(element, part)? {
            TupleMatch::Equal => {}
            TupleMatch::Different => return Ok(TupleMatch::Different),
            TupleMatch::Incomparable => whole = TupleMatch::Incomparable,
        }
    }
    Ok(whole)
}

/// `value`, a member of the set a tuple of names `pattern` is bound over, equals
/// a tuple of that shape. A value `=` cannot compare with one is TLC's error, and
/// so is any other value where the binding expression gives the names no value.
pub(crate) fn matches_tuple(
    value: &Value,
    pattern: &TuplePattern,
    unmatched: Unmatched,
) -> Result<bool> {
    match (tuple_match(value, pattern)?, unmatched) {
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

/// `value \in set` for an enumerated set. On a miss, TLC's error when `value`
/// cannot be compared with some member: whether they are equal is not specified,
/// and TLC compares `value` with every member before it finds a miss.
pub(crate) fn set_contains(set: &Arc<BTreeSet<Value>>, value: &Value) -> Result<bool> {
    let (contained, undecided) = noted_by(|| set.contains(value));
    if contained {
        return Ok(true);
    }
    if undecided.is_some() {
        return equals_a_member(set, value);
    }
    match incomparable_member(value, set).and_then(|member| mismatch(member, value, true)) {
        Some(message) => Err(EvalError::incomparable(message)),
        None => Ok(false),
    }
}

/// The value of the function `entries` at `key`, `None` when `key` is not in its domain,
/// which is tested as `set_contains` tests it.
pub(crate) fn entry_at<'a>(
    entries: &'a BTreeMap<Value, Value>,
    key: &Value,
) -> Result<Option<&'a Value>> {
    let (found, undecided) = noted_by(|| entries.get(key));
    if undecided.is_some() {
        let keys = entries.keys().cloned().collect();
        return Ok(match lenient(equals_a_member(&keys, key))? {
            true => entries
                .iter()
                .find(|(other, _)| matches!(values_equal(other, key), Ok(true)))
                .map(|(_, value)| value),
            false => None,
        });
    }
    if found.is_none() {
        miss_is_comparable(entries, key)?;
    }
    Ok(found)
}

/// TLC's error when `key`, which is not in the domain of `entries`, cannot be compared with
/// an element of it.
fn miss_is_comparable(entries: &BTreeMap<Value, Value>, key: &Value) -> Result<()> {
    if mismatch_is_false()
        || is_untyped_model(key)
        || key_kind(entries).is_some_and(|atom| compares_with(kind(key), atom))
    {
        return Ok(());
    }
    let is_costly_to_compare = matches!(key, Value::Set(_) | Value::Fn(_));
    if is_costly_to_compare && have_comparable_shapes(std::iter::once(key).chain(entries.keys())) {
        return Ok(());
    }
    let incomparable = entries
        .keys()
        .find(|other| cannot_compare(other, key))
        .and_then(|other| mismatch(other, key, true));
    match incomparable {
        Some(message) => Err(EvalError::incomparable(message)),
        None => Ok(()),
    }
}

/// `atom_kind` of the domain of `entries`.
fn key_kind(entries: &BTreeMap<Value, Value>) -> Option<Kind> {
    let ((first, _), (last, _)) = (entries.first_key_value()?, entries.last_key_value()?);
    atom_kind_between(first, last, entries.keys())
}

fn compares_with(kind: Kind, atom: Kind) -> bool {
    kinds_incomparable(kind, atom) == Some(false)
}

/// Whether the elements of both domains are atoms of kinds that can be compared.
fn have_comparable_atoms(left: &BTreeMap<Value, Value>, right: &BTreeMap<Value, Value>) -> bool {
    match (key_kind(left), key_kind(right)) {
        (Some(left), Some(right)) => compares_with(left, right),
        _ => left.is_empty() || right.is_empty(),
    }
}

/// Whether any two of `values` can be compared, seen from what they are built like. An
/// element of another kind is often the last one of a domain, so it is best among the
/// first of `values`.
fn have_comparable_shapes<'a>(values: impl IntoIterator<Item = &'a Value>) -> bool {
    let mut shape = Shape::default();
    values.into_iter().all(|value| shape.admits(value))
}

/// [`have_comparable_shapes`] of the elements of both domains.
fn have_domains_of_comparable_shapes(
    left: &BTreeMap<Value, Value>,
    right: &BTreeMap<Value, Value>,
) -> bool {
    let lasts = [left, right]
        .into_iter()
        .filter_map(|entries| entries.last_key_value())
        .map(|(key, _)| key);
    have_comparable_shapes(lasts.chain(right.keys()).chain(left.keys()))
}

/// TLC's error when an element of one domain that is not in the other cannot be compared
/// with an element of it. The elements of the smaller domain are looked up in
/// the other one.
pub(crate) fn domains_are_comparable(
    left: &BTreeMap<Value, Value>,
    right: &BTreeMap<Value, Value>,
) -> Result<()> {
    if have_comparable_atoms(left, right) {
        return Ok(());
    }
    let (smaller, larger) = match left.len() < right.len() {
        true => (left, right),
        false => (right, left),
    };
    if smaller.len() > 1 && have_domains_of_comparable_shapes(left, right) {
        return Ok(());
    }
    entries_at(larger, smaller).map(|_| ())
}

/// Whether the elements of the domain are atoms of one kind or [`have_comparable_shapes`],
/// so that any two of them can be compared.
pub(crate) fn has_a_comparable_domain(entries: &BTreeMap<Value, Value>) -> bool {
    key_kind(entries).is_some()
        || have_comparable_shapes(entries.keys().next_back().into_iter().chain(entries.keys()))
}

/// TLC's error when two elements of the domain of `entries` cannot be compared.
pub(crate) fn domain_is_comparable(entries: &BTreeMap<Value, Value>) -> Result<()> {
    if has_a_comparable_domain(entries) {
        return Ok(());
    }
    let domain = Arc::new(entries.keys().cloned().collect());
    misses_are_comparable(&domain, &domain, entries.keys(), entries.len())
}

/// `entry_at` for every key of `keys`.
pub(crate) fn entries_at<'a>(
    entries: &'a BTreeMap<Value, Value>,
    keys: &BTreeMap<Value, Value>,
) -> Result<Vec<Option<&'a Value>>> {
    let (found, undecided) = noted_by(|| {
        keys.keys()
            .map(|key| entries.get(key))
            .collect::<Vec<Option<&Value>>>()
    });
    if undecided.is_some() {
        return keys.keys().map(|key| entry_at(entries, key)).collect();
    }
    let mut missed = keys.keys().zip(&found).filter(|(_, value)| value.is_none());
    let misses = missed.clone().count();
    if misses == 0 || have_comparable_atoms(entries, keys) {
        return Ok(found);
    }
    if misses <= FEW_MEMBERS || misses * entries.len() <= MANY_COMPARISONS {
        missed.try_for_each(|(key, _)| miss_is_comparable(entries, key))?;
        return Ok(found);
    }
    if have_domains_of_comparable_shapes(entries, keys) {
        return Ok(found);
    }
    let domain = |function: &BTreeMap<Value, Value>| Arc::new(function.keys().cloned().collect());
    misses_are_comparable(
        &domain(keys),
        &domain(entries),
        missed.map(|(key, _)| key),
        misses,
    )?;
    Ok(found)
}

/// How many members each member of two sets is compared with on average before it is
/// worth finding out which of them may not be comparable, which reads both sets whole.
const MANY_COMPARISONS: usize = 64;

/// How many before it is worth reading them to see whether they all have one shape.
const SOME_COMPARISONS: usize = 4;

/// How many times larger than the other a set is when what is known about it is worth
/// more than reading it again.
const MUCH_LARGER: usize = 8;

/// TLC's error when one of `missed`, the elements of `whole` that are not in `set`,
/// cannot be compared with a member of `set`, as for `value \in set`.
pub(crate) fn misses_are_comparable<'a>(
    whole: &Arc<BTreeSet<Value>>,
    set: &Arc<BTreeSet<Value>>,
    missed: impl IntoIterator<Item = &'a Value>,
    misses: usize,
) -> Result<()> {
    if mismatch_is_false() || set.is_empty() || kinds_are_comparable(whole, set) {
        return Ok(());
    }
    let pairs = misses * set.len();
    let members = whole.len() + set.len();
    let reads_both = pairs > MANY_COMPARISONS * members;
    let is_worth_reading = pairs > SOME_COMPARISONS * members;
    let is_comparable = pairs > ORDERED_MEMBERS
        && if set.len() <= FEW_MEMBERS || set.len() < whole.len() / MUCH_LARGER && was_asked(whole)
        {
            set.iter().all(|member| all_comparable(whole, member))
        } else if whole.len() < set.len() / MUCH_LARGER {
            let is_known = match reads_both {
                true => was_asked(set),
                false => is_asked_about(set),
            };
            is_known && whole.iter().all(|value| all_comparable(set, value))
        } else {
            is_worth_reading && have_one_shape(whole, set)
                || pairs > members && set.iter().all(|member| all_comparable(whole, member))
        };
    if is_comparable {
        return Ok(());
    }
    let message = if reads_both {
        let unlike = Unlike::between(whole, set);
        missed.into_iter().find_map(|value| {
            unlike
                .members_for(value)
                .find(|member| cannot_compare(member, value))
                .and_then(|member| mismatch(member, value, true))
        })
    } else {
        missed.into_iter().find_map(|value| {
            incomparable_member(value, set).and_then(|member| mismatch(member, value, true))
        })
    };
    match message {
        Some(message) => Err(EvalError::incomparable(message)),
        None => Ok(()),
    }
}

/// Whether every member of both sets has the shape of the first one of `right`, so that
/// any two of them can be compared. A member of another kind is often the last one, so
/// those are read first.
fn have_one_shape(left: &BTreeSet<Value>, right: &BTreeSet<Value>) -> bool {
    right.first().is_some_and(|first| {
        let lasts = left.last().into_iter().chain(right.last());
        let mut members = lasts.chain(right).chain(left);
        members.all(|member| has_shape_of(member, first))
    })
}

/// Whether `value` is built as `shape` is, down to atoms of the same kinds. The members of
/// a set all have the shape of its first one, which an empty set does not have. Sets of more
/// than a few members are not read.
fn has_shape_of(value: &Value, shape: &Value) -> bool {
    match (value, shape) {
        (Value::Int(_), Value::Int(_))
        | (Value::Str(_), Value::Str(_))
        | (Value::Bool(_), Value::Bool(_)) => true,
        (Value::Model(_), Value::Model(_)) => kind(value) == kind(shape),
        (Value::Tuple(parts), Value::Tuple(shapes)) => {
            parts.len() == shapes.len()
                && parts
                    .iter()
                    .zip(shapes.iter())
                    .all(|(part, shape)| has_shape_of(part, shape))
        }
        (Value::Record(fields), Value::Record(shapes)) => {
            fields.len() == shapes.len()
                && fields
                    .iter()
                    .zip(shapes.iter())
                    .all(|((name, part), (shape_name, shape))| {
                        name == shape_name && has_shape_of(part, shape)
                    })
        }
        (Value::Set(members), Value::Set(shapes)) => {
            members.len() <= FEW_MEMBERS
                && shapes
                    .first()
                    .is_some_and(|shape| members.iter().all(|member| has_shape_of(member, shape)))
        }
        _ => false,
    }
}

/// Whether all members of both sets are atoms of kinds that can be compared.
fn kinds_are_comparable(left: &BTreeSet<Value>, right: &BTreeSet<Value>) -> bool {
    match (atom_kind(left), atom_kind(right)) {
        (Some(left), Some(right)) => kinds_incomparable(left, right) == Some(false),
        _ => false,
    }
}

/// `value \in set` when the order of the values does not find a value held by its
/// parts, or among such members: `value` is compared with each member. Of the
/// comparisons that decide nothing, an undecided one is reported before one TLC
/// cannot make.
fn equals_a_member(set: &BTreeSet<Value>, value: &Value) -> Result<bool> {
    let (mut undecided, mut incomparable) = (None, None);
    for member in set {
        match values_equal(member, value) {
            Ok(true) => return Ok(true),
            Ok(false) => {}
            Err(error @ EvalError::Undecided { .. }) => {
                undecided.get_or_insert(error);
            }
            Err(error @ EvalError::Incomparable { .. }) => {
                incomparable.get_or_insert(error);
            }
            Err(error) => return Err(error),
        }
    }
    match undecided.or(incomparable) {
        Some(error) => Err(error),
        None => Ok(false),
    }
}

/// `value \in set` for the value `set` of a set.
pub(crate) fn value_contains(set: &Value, value: &Value) -> Result<bool> {
    match (set, value) {
        (Value::Set(elements), _) => set_contains(elements, value),
        (Value::IntSet(domain), _) => infinite_set_contains(*domain, value),
        (Value::InfiniteSet(set), Value::Int(n)) if set.contains_integer(*n) => Ok(true),
        (Value::InfiniteSet(set), _)
            if !set.others().is_empty() && set_contains(set.others(), value)? =>
        {
            Ok(true)
        }
        (Value::InfiniteSet(_), Value::Int(_)) => Ok(false),
        (Value::InfiniteSet(_), _) if is_untyped_model(value) => Ok(false),
        (Value::InfiniteSet(_), _) => Err(not_in_infinite_set(value, &format_value(set))),
        (Value::LazySet(set), _) => super::infinite_sets::contains(set, value),
        _ => Err(EvalError::type_mismatch("Set", set.clone())),
    }
}

/// Whether every part of a value is in its set, as `[a : S, b : T]`, `[D -> R]`,
/// `S \X T`, `SUBSET S`, `Seq(S)` and `\subseteq` decide: a part definitely outside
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
/// that is not an untyped model value.
pub(crate) fn infinite_set_contains(domain: IntDomain, value: &Value) -> Result<bool> {
    let comparable = matches!(
        (domain, value),
        (IntDomain::Nat | IntDomain::Int, Value::Int(_)) | (IntDomain::String, Value::Str(_))
    ) || is_untyped_model(value);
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

/// The error of comparing `left` and `right`, given `left != right`, when whether
/// they are equal is not specified; `None` when they are unequal. Without
/// `describe` the error is an empty message, so a search over many pairs formats
/// only the one it reports.
fn mismatch(left: &Value, right: &Value, describe: bool) -> Option<String> {
    #[cfg(test)]
    tests::count_a_comparison();
    let shown = |value: &Value| match value {
        Value::Bool(true) => "TRUE".to_string(),
        Value::Bool(false) => "FALSE".to_string(),
        other => format_value_capped(other),
    };
    let report = |text: &dyn Fn() -> String| Some(if describe { text() } else { String::new() });
    match (left, right) {
        (Value::Model(_), other) | (other, Value::Model(_)) => {
            let typed = match left {
                Value::Model(_) => left,
                _ => right,
            };
            if kinds_incomparable(kind(typed), kind(other)) != Some(true) {
                return None;
            }
            report(&|| match other {
                Value::Model(_) => format!(
                    "Attempted to check equality of the differently-typed model values {} and {}",
                    shown(left),
                    shown(right)
                ),
                _ => format!(
                    "Attempted to check equality of the typed model value {} and the non-model value: {}",
                    shown(typed),
                    shown(other)
                ),
            })
        }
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
pub(crate) enum Kind {
    Bool,
    Int,
    Str,
    /// A model value without a type.
    Model,
    /// A model value of the type that this character names.
    TypedModel(char),
    Set,
    Function,
}

/// The kind of the model value `name`.
fn model_kind(name: &str) -> Kind {
    let mut characters = name.chars();
    match (characters.next(), characters.next(), characters.next()) {
        (Some(letter), Some('_'), Some(_)) => Kind::TypedModel(letter),
        _ => Kind::Model,
    }
}

/// Whether `value` is a model value that differs from every other value. One with a type
/// can only be compared with model values.
pub(crate) fn is_untyped_model(value: &Value) -> bool {
    kind(value) == Kind::Model
}

pub(crate) fn kind(value: &Value) -> Kind {
    match value {
        Value::Bool(_) => Kind::Bool,
        Value::Int(_) => Kind::Int,
        Value::Str(_) => Kind::Str,
        Value::Model(name) => model_kind(name),
        Value::Set(_) | Value::IntSet(_) | Value::InfiniteSet(_) | Value::LazySet(_) => Kind::Set,
        Value::Tuple(_) | Value::Fn(_) | Value::Record(_) | Value::LazyFn(_) => Kind::Function,
    }
}

/// How two different values of these kinds compare: `Some(true)` an error,
/// `Some(false)` unequal, `None` decided by the values.
fn kinds_incomparable(left: Kind, right: Kind) -> Option<bool> {
    match (left, right) {
        (Kind::Model, _) | (_, Kind::Model) => Some(false),
        (Kind::Bool, Kind::Bool) | (Kind::Int, Kind::Int) | (Kind::Str, Kind::Str) => Some(false),
        (Kind::TypedModel(left), Kind::TypedModel(right)) => Some(left != right),
        (Kind::Set, Kind::Set) | (Kind::Function, Kind::Function) => None,
        _ => Some(true),
    }
}

/// The kind of every member of `set`, when they are all booleans, integers,
/// strings or model values of one type or of none, which `Value`'s order groups by kind.
pub(crate) fn atom_kind(set: &BTreeSet<Value>) -> Option<Kind> {
    atom_kind_between(set.first()?, set.last()?, set.iter())
}

/// `atom_kind` of the set of `members`, with these two as its first and its last one. The
/// order of values puts typed model values among those that have no type.
fn atom_kind_between<'a>(
    first: &Value,
    last: &Value,
    mut members: impl Iterator<Item = &'a Value>,
) -> Option<Kind> {
    let (first, last) = (kind(first), kind(last));
    let is_one_kind = first == last
        && match first {
            Kind::Bool | Kind::Int | Kind::Str | Kind::TypedModel(_) => true,
            Kind::Model => members.all(is_untyped_model),
            Kind::Set | Kind::Function => false,
        };
    is_one_kind.then_some(first)
}

/// Whether two different values cannot be compared, for a search over many members
/// that mostly can.
pub(crate) fn cannot_compare(member: &Value, value: &Value) -> bool {
    !holds_a_difference(member, value) && mismatch(member, value, false).is_some()
}

/// Whether two values are seen to be unequal from atoms of one kind that differ, from
/// the lengths of tuples or the fields of records, from such values of two functions with
/// one domain, or from sets of atoms of one kind.
fn holds_a_difference(left: &Value, right: &Value) -> bool {
    #[cfg(test)]
    tests::count_a_comparison();
    match (left, right) {
        (Value::Bool(l), Value::Bool(r)) => l != r,
        (Value::Int(l), Value::Int(r)) => l != r,
        (Value::Str(l), Value::Str(r)) => l != r,
        (Value::Model(l), Value::Model(r)) => {
            l != r && kinds_incomparable(model_kind(l), model_kind(r)) == Some(false)
        }
        (Value::Tuple(l), Value::Tuple(r)) => {
            l.len() != r.len()
                || l.iter()
                    .zip(r.iter())
                    .any(|(left, right)| holds_a_difference(left, right))
        }
        (Value::Record(l), Value::Record(r)) => {
            l.len() != r.len()
                || l.iter()
                    .zip(r.iter())
                    .any(|((left_field, left), (right_field, right))| {
                        left_field != right_field || holds_a_difference(left, right)
                    })
        }
        (Value::Fn(l), Value::Fn(r)) => {
            l.keys().eq(r.keys())
                && l.values()
                    .zip(r.values())
                    .any(|(left, right)| holds_a_difference(left, right))
        }
        (Value::Set(l), Value::Set(r)) => {
            let atoms = match l.len().cmp(&r.len()) {
                Ordering::Less => atom_kind(r).is_some(),
                Ordering::Equal => atom_kind(l).is_some() && atom_kind(l) == atom_kind(r) && l != r,
                Ordering::Greater => atom_kind(l).is_some(),
            };
            atoms
                || is_not_among(l.first(), r)
                || (l.len() > 1 || r.len() > 1) && is_not_among(r.first(), l)
        }
        _ => false,
    }
}

/// Whether `member` is seen to be unequal to every one of a few values.
fn is_not_among(member: Option<&Value>, set: &BTreeSet<Value>) -> bool {
    set.len() <= ORDERED_MEMBERS
        && member.is_some_and(|member| set.iter().all(|other| holds_a_difference(member, other)))
}

/// A set of tuples or records with more members is searched through its order, so
/// that a set asked about once is not read whole.
const ORDERED_MEMBERS: usize = 32;

/// A set with more members that are short, asked about a short value, is asked for what they
/// have in common, once it was asked about before, instead of comparing each of them with the
/// value.
const SCANNED_MEMBERS: usize = 16;

/// How many atoms and collections a short value is made of at most. What members have in common is found from the
/// whole of each and compared with the whole of a value, where comparing two values mostly ends
/// at the first atoms that differ.
const SHORT_VALUE: usize = 16;

/// Whether a `set` of at most [`ORDERED_MEMBERS`] is asked for what its members have in common.
fn is_summarized_when_small(set: &BTreeSet<Value>, value: &Value) -> bool {
    set.len() > SCANNED_MEMBERS && is_short(value) && set.iter().next_back().is_some_and(is_short)
}

/// Whether `value` is made of at most [`SHORT_VALUE`] atoms and collections, where a set of
/// atoms counts as one.
fn is_short(value: &Value) -> bool {
    atoms_left(value, SHORT_VALUE).is_some()
}

/// What is left of `room` after the atoms and collections of `value`, if it has no more.
fn atoms_left(value: &Value, room: usize) -> Option<usize> {
    let left = room.checked_sub(1)?;
    match value {
        Value::Tuple(parts) => parts
            .iter()
            .try_fold(left, |left, part| atoms_left(part, left)),
        Value::Record(fields) => fields
            .values()
            .try_fold(left, |left, part| atoms_left(part, left)),
        Value::Fn(entries) => entries.iter().try_fold(left, |left, (key, part)| {
            atoms_left(part, atoms_left(key, left)?)
        }),
        Value::Set(members) if atom_kind(members).is_none() => members
            .iter()
            .try_fold(left, |left, member| atoms_left(member, left)),
        _ => Some(left),
    }
}

/// The first member of `set` that `value`, which is not in it, cannot be compared
/// with. The members are compared with `value` one by one only when there are few,
/// or when neither their order nor what all of them have in common decides it.
fn incomparable_member<'a>(value: &Value, set: &'a Arc<BTreeSet<Value>>) -> Option<&'a Value> {
    if is_untyped_model(value) {
        return None;
    }
    let incomparable = |member: &&Value| cannot_compare(member, value);
    match atom_kind(set).map(|atom| kinds_incomparable(kind(value), atom)) {
        Some(Some(false)) => None,
        Some(Some(true)) => set.first(),
        _ if set.len() <= FEW_MEMBERS => set.iter().find(incomparable),
        _ if (set.len() > ORDERED_MEMBERS || is_summarized_when_small(set, value))
            && all_comparable_once_asked(set, value) =>
        {
            None
        }
        _ if set.len() <= ORDERED_MEMBERS
            && !matches!(value, Value::Set(_))
            && set.iter().all(|member| holds_a_difference(member, value)) =>
        {
            None
        }
        _ => match (value, set.first(), set.last()) {
            (Value::Tuple(parts), Some(Value::Tuple(_)), Some(Value::Tuple(_)))
                if set.len() > ORDERED_MEMBERS =>
            {
                incomparable_in_order(set, value, parts.as_ref())
            }
            (Value::Record(fields), Some(Value::Record(_)), Some(Value::Record(_)))
                if set.len() > ORDERED_MEMBERS =>
            {
                incomparable_in_order(set, value, fields.as_ref())
            }
            _ if all_comparable(set, value) => None,
            _ => set.iter().find(incomparable),
        },
    }
}

/// The parts of a tuple or record in the order `Value` compares them.
trait OrderedParts {
    fn parts(&self) -> impl Iterator<Item = &Value>;
    /// The first `count` parts of `self`, followed by `part` in place of the next.
    fn with_part(&self, count: usize, part: Value) -> Value;
    /// The part of `member` at `index`, when the parts before it and its field are
    /// those of `self`.
    fn part_after_same<'a>(&self, member: &'a Value, index: usize) -> Option<&'a Value>;
}

impl OrderedParts for Vec<Value> {
    fn parts(&self) -> impl Iterator<Item = &Value> {
        self.iter()
    }

    fn with_part(&self, count: usize, part: Value) -> Value {
        Value::Tuple(Arc::new(
            self.iter().take(count).cloned().chain([part]).collect(),
        ))
    }

    fn part_after_same<'a>(&self, member: &'a Value, index: usize) -> Option<&'a Value> {
        match member {
            Value::Tuple(parts) if parts.get(..index) == self.get(..index) => parts.get(index),
            _ => None,
        }
    }
}

impl OrderedParts for BTreeMap<Arc<str>, Value> {
    fn parts(&self) -> impl Iterator<Item = &Value> {
        self.values()
    }

    fn with_part(&self, count: usize, part: Value) -> Value {
        let same = self
            .iter()
            .take(count)
            .map(|(field, value)| (field.clone(), value.clone()));
        let next = self.keys().nth(count).map(|field| (field.clone(), part));
        Value::Record(Arc::new(same.chain(next).collect()))
    }

    fn part_after_same<'a>(&self, member: &'a Value, index: usize) -> Option<&'a Value> {
        let Value::Record(fields) = member else {
            return None;
        };
        let (field, part) = fields.iter().nth(index)?;
        (self.keys().nth(index) == Some(field)
            && fields.iter().take(index).eq(self.iter().take(index)))
        .then_some(part)
    }
}

/// `incomparable_member` in a set of tuples or of records. Members that agree with
/// `value` up to a part are next to each other, ordered by the kind of that part.
/// Where all of them hold an atom comparable with an atom of `value`, those that
/// differ there are different values, and only the ones equal there are left to
/// search. Otherwise the members that agree so far are compared one by one, unless
/// all members are known to be comparable.
fn incomparable_in_order<'a>(
    set: &'a Arc<BTreeSet<Value>>,
    value: &Value,
    ordered: &impl OrderedParts,
) -> Option<&'a Value> {
    for (index, part) in ordered.parts().enumerate() {
        let agreeing = |from: Value| {
            set.range(ordered.with_part(index, from)..)
                .map_while(move |member| {
                    ordered
                        .part_after_same(member, index)
                        .map(|other| (member, other))
                })
        };
        let least = Value::Bool(false);
        let after_kind = match part {
            Value::Bool(_) => Some(Value::Int(i64::MIN)),
            Value::Int(_) => Some(Value::Str("".into())),
            Value::Str(_) | Value::Model(_) => Some(Value::set(BTreeSet::new())),
            _ => None,
        };
        let (_, first) = agreeing(least.clone()).next()?;
        let same_kind = after_kind.is_some_and(|after| {
            kinds_incomparable(kind(part), kind(first)) == Some(false)
                && agreeing(after).next().is_none()
                && (matches!(part, Value::Bool(_) | Value::Int(_))
                    || is_untyped_model(part)
                    || compares_with_the_models(part, |from| Some(agreeing(from).next()?.1)))
        });
        if !same_kind {
            let mut members = agreeing(least).map(|(member, _)| member);
            let found = members
                .by_ref()
                .take(ORDERED_MEMBERS)
                .find(|member| cannot_compare(member, value));
            if found.is_some() || members.next().is_none() || all_comparable(set, value) {
                return found;
            }
            return set.iter().find(|member| cannot_compare(member, value));
        }
    }
    None
}

/// Whether `value` can be compared with each of some model values, of which `next_from`
/// gives the first one that is not before its argument.
fn compares_with_the_models<'a>(
    value: &Value,
    next_from: impl Fn(Value) -> Option<&'a Value>,
) -> bool {
    let mut from = Arc::from("");
    while let Some(Value::Model(name)) = next_from(Value::Model(from)) {
        if kinds_incomparable(kind(value), model_kind(name)) != Some(false) {
            return false;
        }
        from = format!("{name}\0").into();
    }
    true
}

/// Whether the members of `set` are all comparable, and so different values.
fn members_all_differ(set: &BTreeSet<Value>) -> bool {
    set.iter().enumerate().all(|(index, member)| {
        set.iter()
            .skip(index + 1)
            .all(|other| mismatch(member, other, false).is_none())
    })
}

/// The members of one set that the other lacks are each compared with the members of
/// the other, first one from each set, as mostly that settles it. A member met as the
/// one that another cannot be compared with settles nothing, and is not tried itself.
fn sets_mismatch(
    left: &Arc<BTreeSet<Value>>,
    right: &Arc<BTreeSet<Value>>,
    describe: bool,
) -> Option<String> {
    if left.is_empty() || right.is_empty() {
        return None;
    }
    let larger = match left.len().cmp(&right.len()) {
        Ordering::Less => Some(right),
        Ordering::Equal => None,
        Ordering::Greater => Some(left),
    };
    if larger.is_some_and(|set| atom_kind(set).is_some() || all_differ_once_asked(set)) {
        return None;
    }
    let (mut left_only, mut right_only) = (left.difference(right), right.difference(left));
    let (mut first, mut met) = (None, BTreeSet::new());
    let mut settles = |member, other| {
        if met.contains(&std::ptr::from_ref::<Value>(member)) {
            return false;
        }
        let Some(incomparable) = incomparable_member(member, other) else {
            return true;
        };
        first.get_or_insert((member, incomparable));
        met.insert(std::ptr::from_ref(incomparable));
        false
    };
    if left_only
        .next()
        .is_some_and(|member| settles(member, right))
        || right_only
            .next()
            .is_some_and(|member| settles(member, left))
        || larger.is_some_and(|set| set.len() > FEW_MEMBERS && all_differ(set))
        || left_only.any(|member| settles(member, right))
        || right_only.any(|member| settles(member, left))
        || larger.is_some_and(|set| members_all_differ(set))
    {
        return None;
    }
    let (member, other) = first?;
    match describe {
        false => Some(String::new()),
        true if left.contains(member) => mismatch(member, other, true),
        true => mismatch(other, member, true),
    }
}

pub(crate) fn set_values_equal(
    left: &Arc<BTreeSet<Value>>,
    right: &Arc<BTreeSet<Value>>,
) -> Result<bool> {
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
    let (left, right) = first?;
    match describe {
        true => mismatch(left, right, true),
        false => Some(String::new()),
    }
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
            if l.iter().map(|(k, _)| k).eq(r.iter().map(|(k, _)| k)) {
                return every_difference_mismatches(
                    l.iter().zip(&r).map(|((_, lv), (_, rv))| (*lv, *rv)),
                    describe,
                );
            }
            let domain = |entries: &[(Value, &Value)]| -> Arc<BTreeSet<Value>> {
                Arc::new(entries.iter().map(|(key, _)| key.clone()).collect())
            };
            sets_mismatch(&domain(&l), &domain(&r), describe)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::infinite_sets::{difference, intersection, union};

    thread_local! {
        static COMPARISONS: Cell<usize> = const { Cell::new(0) };
    }

    pub(super) fn count_a_comparison() {
        COMPARISONS.with(|count| count.set(count.get() + 1));
    }

    fn comparisons_of(body: impl FnOnce()) -> usize {
        let before = COMPARISONS.with(Cell::get);
        body();
        COMPARISONS.with(Cell::get) - before
    }

    fn pair(first: Value, second: Value) -> Value {
        Value::tuple(vec![first, second])
    }

    fn set_of(member: Value) -> Value {
        Value::set(BTreeSet::from([member]))
    }

    fn text(text: &str) -> Value {
        Value::Str(text.into())
    }

    #[test]
    fn the_type_of_a_model_value_is_its_first_character() {
        for (name, typed) in [
            ("p_1", true),
            ("é_1", true),
            ("__a", true),
            ("p_", false),
            ("pp_1", false),
            ("_a", false),
            ("p", false),
        ] {
            assert_eq!(
                !is_untyped_model(&Value::Model(name.into())),
                typed,
                "{name}"
            );
        }
    }

    /// `{{{1}}} = {{{"a"}}}` depends on `1 = "a"`, which every level asks about again:
    /// to look for a difference and to report that there is none.
    #[test]
    fn nested_sets_are_compared_a_few_times_for_each_level() {
        let record = |value: Value| {
            Value::Record(Arc::new(BTreeMap::from([
                ("f".into(), set_of(value.clone())),
                ("g".into(), value),
            ])))
        };
        let nested = |around: &dyn Fn(Value) -> Value, atom: Value| {
            (0..12).fold(atom, |value, _| around(value))
        };
        let (set, tuple) = (set_of, |value| set_of(Value::tuple(vec![value])));
        for around in [&set as &dyn Fn(Value) -> Value, &tuple] {
            let (left, right) = (nested(around, Value::Int(1)), nested(around, text("a")));
            let compared = comparisons_of(|| assert!(values_equal(&left, &right).is_err()));
            assert!(compared < 2_500, "{compared} comparisons");
            let (left, right) = (pair(left, Value::Int(1)), pair(right, Value::Int(2)));
            let compared = comparisons_of(|| assert!(!values_equal(&left, &right).unwrap()));
            assert!(compared < 2_500, "{compared} comparisons");
        }
        let twice = |atom| (0..5).fold(atom, |value, _| record(value));
        let (left, right) = (twice(Value::Int(1)), twice(text("a")));
        let compared = comparisons_of(|| assert!(values_equal(&left, &right).is_err()));
        assert!(compared < 1000, "{compared} comparisons");
    }

    /// Five members unlike the others leave a set with too little in common for a
    /// summary. The set without them has enough, and so have the sets grown from it.
    #[test]
    fn a_set_without_its_odd_members_is_not_searched_for_each_value() {
        type Member = fn(i64) -> Value;
        let shapes: [(Member, Member); 2] = [
            (
                |n| set_of(pair(Value::Int(n), text("s"))),
                |n| set_of(pair(Value::Int(n), Value::Int(0))),
            ),
            (
                |n| pair(set_of(Value::Int(n)), text("s")),
                |n| pair(set_of(Value::Int(n)), Value::Int(0)),
            ),
        ];
        for (odd, usual) in shapes {
            let odd_members: BTreeSet<Value> = (1..=5).map(odd).collect();
            let members = (6..=305).map(usual).chain(odd_members.iter().cloned());
            let whole = Value::set(members.collect());
            let asked = |set: &Value, n: i64| value_contains(set, &usual(n));
            assert!(asked(&whole, 1).is_err() && asked(&whole, 2).is_err());
            let mut set = difference(whole, Value::set(odd_members)).unwrap();
            assert!(!asked(&set, 1).unwrap() && !asked(&set, 2).unwrap());
            for n in 1000..1010 {
                set = union(set, set_of(usual(n))).unwrap();
                let compared = comparisons_of(|| assert!(!asked(&set, n % 5).unwrap()));
                assert!(compared < 100, "{compared} comparisons");
            }
        }
    }

    /// A set of 17 to 32 members compares each of them with the first value asked about, and
    /// none with the next ones.
    #[test]
    fn a_small_set_is_searched_for_the_first_value_only() {
        let edge = |n: i64| {
            pair(
                pair(text("a"), Value::Int(n)),
                pair(text("b"), Value::Int(n)),
            )
        };
        let set = Value::set((1..=20).map(edge).collect());
        let compared =
            |n: i64| comparisons_of(|| assert!(!value_contains(&set, &edge(n)).unwrap()));
        assert!(compared(100) >= 20);
        assert_eq!((101..110).map(compared).sum::<usize>(), 0);
        assert!(value_contains(&set, &Value::Int(1)).is_err());
    }

    /// A scan of long members ends at their first atoms that differ, which costs less than what
    /// they have in common.
    #[test]
    fn a_small_set_of_long_members_is_scanned_for_each_value() {
        let message = |n: i64| {
            let log = Value::Tuple(Arc::new((0..30).map(Value::Int).collect()));
            pair(Value::Int(n), log)
        };
        let set = Value::set((1..=20).map(message).collect());
        let compared =
            |n: i64| comparisons_of(|| assert!(!value_contains(&set, &message(n)).unwrap()));
        assert_eq!((100..110).map(compared).sum::<usize>(), 10 * 20 * 2);
    }

    fn choices() -> Vec<Value> {
        vec![
            Value::Bool(true),
            Value::Int(1),
            Value::Int(2),
            Value::Str("a".into()),
            Value::Str("b".into()),
            Value::Model("m".into()),
            Value::Model("p_1".into()),
            Value::Model("p_2".into()),
            Value::Model("q_1".into()),
            Value::Model("z".into()),
            Value::set(BTreeSet::from([Value::Int(1)])),
            Value::set(BTreeSet::from([Value::Str("a".into())])),
        ]
    }

    fn tuples() -> Vec<Value> {
        let triples = choices().into_iter().flat_map(|a| {
            choices().into_iter().flat_map(move |b| {
                let a = a.clone();
                [Value::Int(1), Value::Str("a".into())]
                    .into_iter()
                    .map(move |c| Value::Tuple(Arc::new(vec![a.clone(), b.clone(), c])))
            })
        });
        let shorter = choices()
            .into_iter()
            .map(|a| Value::Tuple(Arc::new(vec![a])));
        triples.chain(shorter).collect()
    }

    fn records() -> Vec<Value> {
        let names: [[&str; 2]; 3] = [["f", "g"], ["f", "h"], ["e", "g"]];
        names
            .into_iter()
            .flat_map(|[first, second]| {
                choices().into_iter().flat_map(move |a| {
                    choices().into_iter().map(move |b| {
                        Value::Record(Arc::new(BTreeMap::from([
                            (first.into(), a.clone()),
                            (second.into(), b),
                        ])))
                    })
                })
            })
            .collect()
    }

    /// Every set tried holds the values left by dropping some of them, in several
    /// patterns, so that the members around `value` hold parts of one or many kinds.
    #[test]
    fn a_search_through_the_order_finds_what_comparing_every_member_finds() {
        for values in [tuples(), records()] {
            for value in &values {
                for step in 1..=3 {
                    for skipped_kind in [None, Some(Kind::Bool), Some(Kind::Str), Some(Kind::Set)] {
                        let members: BTreeSet<Value> = values
                            .iter()
                            .filter(|member| *member != value)
                            .filter(|member| match member {
                                Value::Tuple(parts) => {
                                    parts.iter().all(|part| Some(kind(part)) != skipped_kind)
                                }
                                Value::Record(fields) => {
                                    fields.values().all(|part| Some(kind(part)) != skipped_kind)
                                }
                                _ => true,
                            })
                            .step_by(step)
                            .cloned()
                            .collect();
                        let set = Arc::new(members);
                        let compared = set
                            .iter()
                            .find(|member| mismatch(member, value, false).is_some());
                        let found = match value {
                            Value::Tuple(parts) => {
                                incomparable_in_order(&set, value, parts.as_ref())
                            }
                            Value::Record(fields) => {
                                incomparable_in_order(&set, value, fields.as_ref())
                            }
                            _ => compared,
                        };
                        assert_eq!(found, compared, "{value:?} in {set:?}");
                    }
                }
            }
        }
    }

    /// Values of many shapes: sets, functions, tuples and records whose parts are
    /// `parts`, some of them told apart only by a string.
    fn built_from(parts: &[Value]) -> Vec<Value> {
        let set = |members: &[&Value]| Value::set(members.iter().copied().cloned().collect());
        let function = |entries: &[(&Value, &Value)]| {
            Value::func(
                entries
                    .iter()
                    .map(|(key, value)| (Value::clone(key), Value::clone(value)))
                    .collect(),
            )
        };
        let record = |fields: &[(&str, &Value)]| {
            Value::Record(Arc::new(
                fields
                    .iter()
                    .map(|(field, value)| ((*field).into(), Value::clone(value)))
                    .collect(),
            ))
        };
        let (zero, one, two) = (Value::Int(0), Value::Int(1), Value::Int(2));
        let (req, ack) = (Value::Str("req".into()), Value::Str("ack".into()));
        let pairs = parts.iter().flat_map(|a| parts.iter().map(move |b| (a, b)));
        let mut values = vec![set(&[]), Value::tuple(Vec::new())];
        values.extend(parts.iter().flat_map(|a| {
            [
                Value::tuple(vec![a.clone()]),
                function(&[(a, &one)]),
                record(&[("t", &req), ("v", a)]),
                record(&[("t", &ack), ("v", a)]),
                record(&[("v", a)]),
            ]
        }));
        values.extend(pairs.flat_map(|(a, b)| {
            [
                set(&[a, b]),
                Value::tuple(vec![a.clone(), b.clone()]),
                function(&[(&zero, a), (&one, b)]),
                function(&[(&two, a), (b, &zero)]),
                record(&[("f", a), ("g", b)]),
            ]
        }));
        values
    }

    /// `left = right` from its definition alone, `None` where it is not specified.
    fn defined_equal(left: &Value, right: &Value) -> Option<bool> {
        match (kind(left), kind(right)) {
            (Kind::Model, _) | (_, Kind::Model) => Some(left == right),
            (Kind::Set, Kind::Set) => match (left, right) {
                (Value::Set(l), Value::Set(r)) => {
                    defined_equal_sets(&l.iter().collect::<Vec<_>>(), &r.iter().collect::<Vec<_>>())
                }
                _ => Some(left == right),
            },
            (Kind::Function, Kind::Function) => {
                let (l, r) = (function_entries(left), function_entries(right));
                let keys = |entries: &[(Value, &Value)]| -> Vec<Value> {
                    entries.iter().map(|(key, _)| key.clone()).collect()
                };
                let (l_keys, r_keys) = (keys(&l), keys(&r));
                let same_domain = defined_equal_sets(
                    &l_keys.iter().collect::<Vec<_>>(),
                    &r_keys.iter().collect::<Vec<_>>(),
                );
                if same_domain != Some(true) {
                    return same_domain;
                }
                all_hold(l.iter().map(|(key, image)| {
                    r.iter()
                        .find(|(other, _)| defined_equal(key, other) == Some(true))
                        .and_then(|(_, other)| defined_equal(image, other))
                }))
            }
            (l, r) if l == r => Some(left == right),
            _ => None,
        }
    }

    fn all_hold(parts: impl Iterator<Item = Option<bool>>) -> Option<bool> {
        let parts: Vec<Option<bool>> = parts.collect();
        match parts.contains(&Some(false)) {
            true => Some(false),
            false => (!parts.contains(&None)).then_some(true),
        }
    }

    fn defined_member(value: &Value, set: &[&Value]) -> Option<bool> {
        all_hold(
            set.iter()
                .map(|m| defined_equal(m, value).map(|same| !same)),
        )
        .map(|out| !out)
    }

    /// Two sets are equal when each member of one is in the other, and not when one
    /// has more members that are known to be different.
    fn defined_equal_sets(left: &[&Value], right: &[&Value]) -> Option<bool> {
        let inside = left
            .iter()
            .map(|value| defined_member(value, right))
            .chain(right.iter().map(|value| defined_member(value, left)));
        let larger = if left.len() > right.len() {
            left
        } else {
            right
        };
        let more_members = left.len() != right.len()
            && larger.iter().enumerate().all(|(index, member)| {
                larger[index + 1..]
                    .iter()
                    .all(|other| defined_equal(member, other) == Some(false))
            });
        all_hold(inside.chain([Some(!more_members)]))
    }

    /// Sets of many shapes, compared with each other and as members of other sets.
    #[test]
    fn equality_of_sets_is_as_defined() {
        let atoms = choices();
        let numbers = [Value::Int(0), Value::Int(1), Value::Model("m".into())];
        let typed = ["m", "p_1", "p_2", "z"].map(|name| Value::Model(name.into()));
        let nested: Vec<Value> = built_from(&atoms).into_iter().step_by(11).collect();
        let tags = [text("req"), text("old"), text("ack"), Value::Int(1)];
        let contents = [Value::Int(1), Value::Int(2), text("x"), text("y")];
        let messages = tags.iter().flat_map(|tag| {
            contents
                .iter()
                .map(|content| Value::tuple(vec![tag.clone(), content.clone()]))
        });
        let pools = [
            messages.collect(),
            atoms.clone(),
            built_from(&numbers),
            built_from(&typed),
            built_from(&atoms),
            built_from(&nested),
        ];
        let mut seed = 7_u64;
        let mut below = |bound: usize| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) as usize % bound
        };
        let mut found = BTreeMap::new();
        for _ in 0..800 {
            for pool in &pools {
                let common: Vec<Value> = (0..below(12))
                    .map(|_| pool[below(pool.len())].clone())
                    .collect();
                let mut set = || {
                    let own = (0..below(3)).map(|_| pool[below(pool.len())].clone());
                    Value::set(common.iter().cloned().chain(own).collect())
                };
                let (left, right) = (set(), set());
                let expected = defined_equal(&left, &right);
                assert_eq!(
                    values_equal(&left, &right).ok(),
                    expected,
                    "{left:?} = {right:?}"
                );
                *found.entry(expected).or_insert(0) += 1;
                let sets: Vec<Value> = (0..6).map(|_| set()).collect();
                let expected = defined_member(&left, &sets.iter().collect::<Vec<_>>());
                let members = Arc::new(sets.iter().cloned().collect());
                assert_eq!(
                    set_contains(&members, &left).ok(),
                    expected,
                    "{left:?} in {sets:?}"
                );
            }
        }
        assert!(found.values().all(|times| *times > 100), "{found:?}");
    }

    /// What is known about all the members of a set must agree with comparing each,
    /// for a set asked about first, asked about again, and grown from one that was.
    #[test]
    fn what_all_members_share_finds_what_comparing_every_member_finds() {
        let atoms = choices();
        let alike = [Value::Int(1), Value::Int(2), Value::Model("m".into())];
        let typed = ["m", "p_1", "p_2", "z"].map(|name| Value::Model(name.into()));
        let nested: Vec<Value> = built_from(&alike).into_iter().step_by(3).collect();
        let message = |tag: Value, content: Value| {
            Value::Record(Arc::new(BTreeMap::from([
                ("t".into(), tag),
                ("v".into(), content),
            ])))
        };
        let messages = (0..40).map(|n| match n % 8 {
            0..=2 => message(Value::Str("req".into()), Value::Int(n)),
            3..=6 => message(Value::Str("ack".into()), Value::Str(format!("{n}").into())),
            _ => message(Value::Int(1), Value::Int(n - 5)),
        });
        let sets = (0..60).map(|n| {
            let other = match n % 10 {
                9 => Value::Str("a".into()),
                m => Value::Int(n + m % 3 + 1),
            };
            Value::set(BTreeSet::from([Value::Int(n - n % 2), other]))
        });
        let pools = [
            messages.collect(),
            sets.collect(),
            built_from(&atoms),
            built_from(&alike),
            built_from(&typed),
            built_from(&typed)
                .into_iter()
                .chain(built_from(&[Value::Model("q_1".into())]))
                .collect(),
            built_from(&nested),
            built_from(&alike)
                .into_iter()
                .chain(built_from(&atoms).into_iter().step_by(7))
                .collect(),
        ];
        let mut seed = 1_u64;
        let mut below = |bound: usize| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) as usize % bound
        };
        let (mut errors, mut answers) = (0, 0);
        for _ in 0..4000 {
            for pool in &pools {
                let (start, step, size) = (below(pool.len()), 1 + below(6), 5 + below(40));
                let members: BTreeSet<Value> = pool
                    .iter()
                    .skip(start)
                    .step_by(step)
                    .take(size)
                    .cloned()
                    .collect();
                let set = Arc::new(members);
                let more = (0..1 + below(8)).map(|_| pool[below(pool.len())].clone());
                let added: Arc<BTreeSet<Value>> = Arc::new(more.collect());
                let queries: Vec<&Value> = (0..4).map(|_| &pool[below(pool.len())]).collect();
                let mut agrees = |set: &Arc<BTreeSet<Value>>| {
                    for value in queries.iter().filter(|value| !set.contains(value)) {
                        let compared = set.iter().find(|m| mismatch(m, value, false).is_some());
                        assert_eq!(
                            incomparable_member(value, set),
                            compared,
                            "{value:?} in {set:?}"
                        );
                        *if compared.is_some() {
                            &mut errors
                        } else {
                            &mut answers
                        } += 1;
                    }
                };
                agrees(&set);
                let drop = 2 + below(9);
                let kept = Value::set(set.iter().skip(drop % 3).step_by(drop).cloned().collect());
                let whole = Value::Set(set.clone());
                let mut made = |operator: fn(Value, Value) -> Result<Value>, left, right| {
                    match with_on_mismatch(OnMismatch::False, || operator(left, right)) {
                        Ok(Value::Set(set)) => {
                            agrees(&set);
                            Value::Set(set)
                        }
                        other => panic!("not a set: {other:?}"),
                    }
                };
                let fewer = made(difference, whole.clone(), kept);
                let grown = made(union, fewer.clone(), Value::Set(added.clone()));
                let common = made(intersection, grown.clone(), whole);
                made(difference, grown, Value::Set(added));
                made(union, common, fewer);
            }
        }
        assert!(errors > 1000 && answers > 1000, "{errors} {answers}");
    }
}
