//! Enumeration of `Nat`, `Int` and the infinite sets built from them.
//!
//! Their values are exact ([`IntegerSet`]): membership, equality, inclusion and
//! set operators on them are decided without a bound. Only a construct that needs
//! the elements, such as a quantifier, sees the bounded range below, unless the
//! run treats the integers as infinite, where it is an error.

use std::cell::Cell;
use std::collections::BTreeSet;

use crate::ast::Value;
use crate::integer_set::IntegerSet;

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

/// What the elements of an infinite set are listed for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Listing {
    /// To stand for the set in a quantifier, `CHOOSE` or assignment: noted for
    /// [`bounded_integer_warnings`], and refused when the run treats the integers
    /// as infinite.
    WithinBound,
    /// To find an element that settles a question by being there.
    Witnesses,
}

/// The elements of an infinite set of integers within the bound, `None` when
/// they cannot be listed.
pub(crate) fn integers(set: &Value, listing: Listing) -> Option<BTreeSet<Value>> {
    let integers = IntegerSet::of(set)?;
    if listing == Listing::WithinBound {
        if super::global_state::symbolic_integers() {
            return None;
        }
        let kind = if integers.has_all_large_negatives() {
            BoundedSet::Int
        } else {
            BoundedSet::Nat
        };
        repeat_enumeration();
        ENUMERATED.with(|enumerated| {
            if enumerated.get().is_none() {
                enumerated.set(Some(kind));
            }
        });
    }
    Some(integers.members_within(BOUND))
}

pub fn reset_bounded_integer_notes() {
    ENUMERATED.with(|enumerated| enumerated.set(None));
}

pub fn bounded_integer_warnings() -> Vec<String> {
    ENUMERATED
        .with(Cell::get)
        .map(|kind| {
            format!(
                "{name} was enumerated as {range} (a quantifier, CHOOSE or assignment over it), where TLC treats {name} as infinite: it rejects \
                 enumerating it, so results that depend on it may differ from TLC; \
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
    use crate::ast::IntDomain;

    #[test]
    fn enumerating_nat_is_noted_once() {
        reset_bounded_integer_notes();
        let count =
            |domain, listing| integers(&Value::IntSet(domain), listing).map(|set| set.len());
        assert_eq!(count(IntDomain::Nat, Listing::Witnesses), Some(101));
        assert!(bounded_integer_warnings().is_empty());
        assert_eq!(count(IntDomain::Nat, Listing::WithinBound), Some(101));
        assert_eq!(count(IntDomain::Int, Listing::WithinBound), Some(201));
        let warnings = bounded_integer_warnings();
        assert_eq!(warnings.len(), 1, "{warnings:?}");
        assert!(
            warnings[0].starts_with("Nat was enumerated as 0..100"),
            "{warnings:?}"
        );
    }

    #[test]
    fn string_is_not_enumerated() {
        let strings = Value::IntSet(IntDomain::String);
        assert_eq!(integers(&strings, Listing::Witnesses), None);
    }
}
