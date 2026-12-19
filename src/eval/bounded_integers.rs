use std::cell::Cell;
use std::collections::BTreeSet;
use std::sync::{Arc, OnceLock};

use crate::ast::Value;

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

    fn excludes_only_by_bound(self, n: i64) -> bool {
        match self {
            BoundedSet::Nat => n > BOUND,
            BoundedSet::Int => !(-BOUND..=BOUND).contains(&n),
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

fn may_be_bounded(set: &BTreeSet<Value>) -> bool {
    let len = set.len() as i64;
    len == BOUND + 1 || len == 2 * BOUND + 1
}

#[derive(Clone, Copy)]
struct Notes {
    membership: Option<(i64, BoundedSet)>,
    enumeration: Option<BoundedSet>,
}

thread_local! {
    static NOTES: Cell<Notes> = const {
        Cell::new(Notes {
            membership: None,
            enumeration: None,
        })
    };
}

pub(crate) fn note_missing_member(set: &Arc<BTreeSet<Value>>, value: &Value) {
    let Value::Int(n) = *value else {
        return;
    };
    if (-BOUND..=BOUND).contains(&n) || !may_be_bounded(set) {
        return;
    }
    let Some(kind) = bounded_set_kind(set) else {
        return;
    };
    if !kind.excludes_only_by_bound(n) {
        return;
    }
    NOTES.with(|notes| {
        let current = notes.get();
        if current.membership.is_none() {
            notes.set(Notes {
                membership: Some((n, kind)),
                ..current
            });
        }
    });
}

pub(crate) fn contains_member(set: &Arc<BTreeSet<Value>>, value: &Value) -> bool {
    let found = set.contains(value);
    if !found {
        note_missing_member(set, value);
    }
    found
}

pub(crate) fn is_subset_of(subset: &BTreeSet<Value>, set: &Arc<BTreeSet<Value>>) -> bool {
    if subset.is_subset(set) {
        return true;
    }
    if may_be_bounded(set) {
        let mut missing = subset.iter().filter(|value| !set.contains(value));
        if let Some(first) = missing.next()
            && missing.all(|value| excluded_only_by_bound(set, value))
        {
            note_missing_member(set, first);
        }
    }
    false
}

fn excluded_only_by_bound(set: &Arc<BTreeSet<Value>>, value: &Value) -> bool {
    match (bounded_set_kind(set), value) {
        (Some(kind), Value::Int(n)) => kind.excludes_only_by_bound(*n),
        _ => false,
    }
}

pub(crate) fn note_enumeration(set: &Arc<BTreeSet<Value>>) {
    if !may_be_bounded(set) {
        return;
    }
    let Some(kind) = bounded_set_kind(set) else {
        return;
    };
    NOTES.with(|notes| {
        let current = notes.get();
        if current.enumeration.is_none() {
            notes.set(Notes {
                enumeration: Some(kind),
                ..current
            });
        }
    });
}

pub fn reset_bounded_integer_notes() {
    NOTES.with(|notes| {
        notes.set(Notes {
            membership: None,
            enumeration: None,
        })
    });
}

pub fn bounded_integer_warnings() -> Vec<String> {
    let notes = NOTES.with(Cell::get);
    let advice =
        "pass --symbolic-integers (cfg SYMBOLIC_INTEGERS TRUE) to treat Nat and Int as infinite";
    let membership = notes.membership.map(|(n, kind)| {
        format!(
            "{n} \\in {name} was FALSE only because {name} is bounded to {range} by default; \
             TLC finds it TRUE. Results that depend on it may be wrong: {advice}",
            name = kind.name(),
            range = kind.range(),
        )
    });
    let enumeration = notes.enumeration.map(|kind| {
        format!(
            "{name} was enumerated as {range} (a quantifier, CHOOSE, Cardinality, set construction or \
             assignment over it), where TLC treats {name} as infinite: it rejects enumerating \
             it and decides membership exactly, so results that depend on it may differ from \
             TLC: {advice}",
            name = kind.name(),
            range = kind.range(),
        )
    });
    membership.into_iter().chain(enumeration).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_miss_above_the_bound_of_nat_is_noted_once() {
        reset_bounded_integer_notes();
        let Value::Set(nat) = bounded_nat() else {
            panic!("bounded Nat is a set");
        };
        assert!(!contains_member(&nat, &Value::Int(1000)));
        assert!(!contains_member(&nat, &Value::Int(2000)));
        let warnings = bounded_integer_warnings();
        assert_eq!(warnings.len(), 1, "{warnings:?}");
        assert!(warnings[0].starts_with("1000 \\in Nat"), "{warnings:?}");
    }

    #[test]
    fn a_negative_value_is_not_a_bound_miss_for_nat() {
        reset_bounded_integer_notes();
        let Value::Set(nat) = bounded_nat() else {
            panic!("bounded Nat is a set");
        };
        assert!(!contains_member(&nat, &Value::Int(-1000)));
        assert!(!contains_member(&nat, &Value::Str(Arc::from("a"))));
        assert!(bounded_integer_warnings().is_empty());
    }

    #[test]
    fn a_miss_below_the_bound_of_int_is_noted() {
        reset_bounded_integer_notes();
        let Value::Set(int) = bounded_int() else {
            panic!("bounded Int is a set");
        };
        assert!(!contains_member(&int, &Value::Int(-1000)));
        let warnings = bounded_integer_warnings();
        assert_eq!(warnings.len(), 1, "{warnings:?}");
        assert!(warnings[0].starts_with("-1000 \\in Int"), "{warnings:?}");
    }

    #[test]
    fn an_equal_set_written_out_is_not_the_bounded_set() {
        reset_bounded_integer_notes();
        let written: Arc<BTreeSet<Value>> = Arc::new((0..=BOUND).map(Value::Int).collect());
        assert!(!contains_member(&written, &Value::Int(1000)));
        note_enumeration(&written);
        assert!(bounded_integer_warnings().is_empty());
    }
}
