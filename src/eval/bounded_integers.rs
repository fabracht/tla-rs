use std::cell::Cell;
use std::collections::BTreeSet;
use std::sync::{Arc, OnceLock};

use crate::ast::{IntDomain, Value};

const BOUND: i64 = 100;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BoundedSet {
    Nat,
    Int,
}

impl BoundedSet {
    fn name(self) -> &'static str {
        match self {
            BoundedSet::Nat => "Nat",
            BoundedSet::Int => "Int",
        }
    }

    fn range(self) -> &'static str {
        match self {
            BoundedSet::Nat => "0..100",
            BoundedSet::Int => "-100..100",
        }
    }

    fn domain(self) -> IntDomain {
        match self {
            BoundedSet::Nat => IntDomain::Nat,
            BoundedSet::Int => IntDomain::Int,
        }
    }
}

struct BoundedSets {
    nat: Arc<BTreeSet<Value>>,
    int: Arc<BTreeSet<Value>>,
}

fn bounded_sets() -> &'static BoundedSets {
    static SETS: OnceLock<BoundedSets> = OnceLock::new();
    SETS.get_or_init(|| BoundedSets {
        nat: Arc::new((0..=BOUND).map(Value::Int).collect()),
        int: Arc::new((-BOUND..=BOUND).map(Value::Int).collect()),
    })
}

pub(crate) fn bounded_nat() -> Value {
    Value::Set(bounded_sets().nat.clone())
}

pub(crate) fn bounded_int() -> Value {
    Value::Set(bounded_sets().int.clone())
}

fn bounded_set_kind(set: &Arc<BTreeSet<Value>>) -> Option<BoundedSet> {
    let sets = bounded_sets();
    if Arc::ptr_eq(set, &sets.nat) {
        Some(BoundedSet::Nat)
    } else if Arc::ptr_eq(set, &sets.int) {
        Some(BoundedSet::Int)
    } else {
        None
    }
}

/// Whether `value` is `Nat` or `Int`: the bounded set the search uses for it,
/// or the infinite set under `--symbolic-integers`.
pub(crate) fn is_nat_or_int(value: &Value) -> bool {
    match value {
        Value::IntSet(_) => true,
        Value::Set(set) => bounded_set_kind(set).is_some(),
        _ => false,
    }
}

/// Whether `left` and `right` are equal and stand for the same value: the bounded `Nat`
/// equals `0..100`, inside another collection as well, and stands for another set.
pub(crate) fn is_same_value(left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Value::Set(left), Value::Set(right)) => {
            Arc::ptr_eq(left, right)
                || (left.len() == right.len()
                    && unbounded_domain(left).is_none()
                    && unbounded_domain(right).is_none()
                    && are_same_values(left.iter(), right.iter()))
        }
        (Value::Tuple(left), Value::Tuple(right)) => {
            Arc::ptr_eq(left, right)
                || (left.len() == right.len() && are_same_values(left.iter(), right.iter()))
        }
        (Value::Fn(left), Value::Fn(right)) => {
            Arc::ptr_eq(left, right)
                || (left.len() == right.len()
                    && are_same_values(left.keys(), right.keys())
                    && are_same_values(left.values(), right.values()))
        }
        (Value::Record(left), Value::Record(right)) => {
            Arc::ptr_eq(left, right)
                || (left.len() == right.len()
                    && left.keys().eq(right.keys())
                    && are_same_values(left.values(), right.values()))
        }
        _ => is_same_scalar(left, right),
    }
}

fn are_same_values<'a>(
    mut left: impl Iterator<Item = &'a Value>,
    mut right: impl Iterator<Item = &'a Value>,
) -> bool {
    left.all(|value| {
        right
            .next()
            .is_some_and(|other| is_same_value(value, other))
    })
}

/// Whether `left` and `right` are the same scalar; two collections are not.
pub(crate) fn is_same_scalar(left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Value::Bool(left), Value::Bool(right)) => left == right,
        (Value::Int(left), Value::Int(right)) => left == right,
        (Value::Str(left), Value::Str(right)) | (Value::Model(left), Value::Model(right)) => {
            left == right
        }
        (Value::IntSet(left), Value::IntSet(right)) => left == right,
        _ => false,
    }
}

fn may_be_bounded(set: &BTreeSet<Value>) -> bool {
    let len = set.len() as i64;
    len == BOUND + 1 || len == 2 * BOUND + 1
}

/// The infinite set `set` stands for when it is the bounded `Nat` or `Int` of
/// the run (the same allocation, not an equal set written out): membership in it
/// is decided against that infinite set, as TLC decides it, and only
/// enumerating it is bounded.
pub(crate) fn unbounded_domain(set: &Arc<BTreeSet<Value>>) -> Option<IntDomain> {
    if !may_be_bounded(set) {
        return None;
    }
    bounded_set_kind(set).map(BoundedSet::domain)
}

/// `subset \subseteq set`, decided against `Nat` or `Int` when `set` is one of
/// the bounded sets.
pub(crate) fn is_subset_of(subset: &BTreeSet<Value>, set: &Arc<BTreeSet<Value>>) -> bool {
    match unbounded_domain(set) {
        Some(domain) => subset.iter().all(|value| domain.contains(value)),
        None => subset.is_subset(set),
    }
}

thread_local! {
    static ENUMERATED: Cell<Option<BoundedSet>> = const { Cell::new(None) };
    static ENUMERATIONS_EVER: Cell<u64> = const { Cell::new(0) };
}

/// How many times a bounded set was enumerated on this thread, or a value found by
/// doing so was reused ([`repeat_enumeration`]). It never goes down, so a value
/// evaluated while it stayed the same depends on no enumeration, even one whose
/// result was discarded.
pub(crate) fn enumerations_ever() -> u64 {
    ENUMERATIONS_EVER.with(Cell::get)
}

/// Counts the reuse of a value found by enumerating a bounded set.
pub(crate) fn repeat_enumeration() {
    ENUMERATIONS_EVER.with(|count| count.set(count.get() + 1));
}

pub(crate) fn note_enumeration(set: &Arc<BTreeSet<Value>>) {
    if !may_be_bounded(set) {
        return;
    }
    let Some(kind) = bounded_set_kind(set) else {
        return;
    };
    repeat_enumeration();
    ENUMERATED.with(|enumerated| {
        if enumerated.get().is_none() {
            enumerated.set(Some(kind));
        }
    });
}

pub fn reset_bounded_integer_notes() {
    ENUMERATED.with(|enumerated| enumerated.set(None));
}

pub fn bounded_integer_warnings() -> Vec<String> {
    ENUMERATED
        .with(Cell::get)
        .map(|kind| {
            format!(
                "{name} was enumerated as {range} (a quantifier, CHOOSE, Cardinality, set \
                 construction or assignment over it), where TLC treats {name} as infinite: it \
                 rejects enumerating it, so results that depend on it may differ from TLC; \
                 membership in {name} is exact. Pass --symbolic-integers (cfg SYMBOLIC_INTEGERS \
                 TRUE) to treat Nat and Int as infinite",
                name = kind.name(),
                range = kind.range(),
            )
        })
        .into_iter()
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bounded(set: Value) -> Arc<BTreeSet<Value>> {
        let Value::Set(set) = set else {
            panic!("a bounded integer set is a set");
        };
        set
    }

    #[test]
    fn the_bounded_sets_stand_for_nat_and_int() {
        assert_eq!(
            unbounded_domain(&bounded(bounded_nat())),
            Some(IntDomain::Nat)
        );
        assert_eq!(
            unbounded_domain(&bounded(bounded_int())),
            Some(IntDomain::Int)
        );
    }

    #[test]
    fn subsets_of_the_bounded_sets_are_decided_exactly() {
        let nat = bounded(bounded_nat());
        let int = bounded(bounded_int());
        let large: BTreeSet<Value> = [Value::Int(1), Value::Int(1000)].into();
        let negative: BTreeSet<Value> = [Value::Int(-1000)].into();
        assert!(is_subset_of(&large, &nat));
        assert!(!is_subset_of(&negative, &nat));
        assert!(is_subset_of(&negative, &int));
    }

    #[test]
    fn an_equal_set_written_out_is_not_the_bounded_set() {
        reset_bounded_integer_notes();
        let written: Arc<BTreeSet<Value>> = Arc::new((0..=BOUND).map(Value::Int).collect());
        assert_eq!(unbounded_domain(&written), None);
        let large: BTreeSet<Value> = [Value::Int(1000)].into();
        assert!(!is_subset_of(&large, &written));
        note_enumeration(&written);
        assert!(bounded_integer_warnings().is_empty());
    }

    #[test]
    fn enumerating_nat_is_noted_once() {
        reset_bounded_integer_notes();
        note_enumeration(&bounded(bounded_nat()));
        note_enumeration(&bounded(bounded_int()));
        let warnings = bounded_integer_warnings();
        assert_eq!(warnings.len(), 1, "{warnings:?}");
        assert!(
            warnings[0].starts_with("Nat was enumerated as 0..100"),
            "{warnings:?}"
        );
    }
}
