//! Enumeration of `Nat`, `Int` and the infinite sets built from them.
//!
//! Their values are exact ([`IntegerSet`]): membership, equality, inclusion and
//! set operators on them are decided without a bound. Only a construct that needs
//! the elements, such as a quantifier, sees the bounded range below, unless the
//! run treats the integers as infinite, where it is an error.

use std::cell::Cell;
use std::collections::BTreeSet;
use std::sync::Arc;

use super::error::{EvalError, Result};
use crate::ast::Value;
use crate::checker::format_value;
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
    static ENUMERATIONS: Cell<u64> = const { Cell::new(0) };
}

pub(crate) fn is_infinite(value: &Value) -> bool {
    matches!(value, Value::IntSet(_) | Value::InfiniteSet(_))
}

/// The elements of the set `set`: of an infinite set of integers, those within
/// the bound, noted for [`bounded_integer_warnings`] and [`Enumerations`].
pub(crate) fn set_elements(set: Value) -> Result<BTreeSet<Value>> {
    if let Value::Set(elements) = set {
        return Ok(Arc::unwrap_or_clone(elements));
    }
    if !is_infinite(&set) {
        return Err(EvalError::type_mismatch("Set", set));
    }
    let Some(integers) = IntegerSet::of(&set).filter(|_| !super::global_state::symbolic_integers())
    else {
        return Err(EvalError::domain_error(format!(
            "cannot enumerate the infinite set {}",
            format_value(&set)
        )));
    };
    let kind = if integers.has_all_large_negatives() {
        BoundedSet::Int
    } else {
        BoundedSet::Nat
    };
    ENUMERATIONS.with(|count| count.set(count.get() + 1));
    ENUMERATED.with(|enumerated| {
        if enumerated.get().is_none() {
            enumerated.set(Some(kind));
        }
    });
    Ok(integers.members_within(BOUND))
}

/// The enumerations of infinite sets within the bound up to a point of the run: a
/// value evaluated since then with none added holds no truncated set.
#[derive(Clone, Copy)]
pub(crate) struct Enumerations {
    count: u64,
    noted: Option<BoundedSet>,
}

impl Enumerations {
    pub(crate) fn so_far() -> Self {
        Enumerations {
            count: ENUMERATIONS.with(Cell::get),
            noted: ENUMERATED.with(Cell::get),
        }
    }

    pub(crate) fn added(self) -> bool {
        ENUMERATIONS.with(Cell::get) != self.count
    }

    /// Forgets those added since: what they gave is not used.
    pub(crate) fn forget_added(self) {
        ENUMERATIONS.with(|count| count.set(self.count));
        ENUMERATED.with(|enumerated| enumerated.set(self.noted));
    }
}

pub fn reset_bounded_integer_notes() {
    ENUMERATED.with(|enumerated| enumerated.set(None));
}

pub fn bounded_integer_warnings() -> Vec<String> {
    ENUMERATED
        .with(Cell::get)
        .map(|kind| {
            format!(
                "{name} was enumerated as {range} (a quantifier, CHOOSE, set construction or \
                 assignment over it), where TLC treats {name} as infinite: it rejects \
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
        let before = Enumerations::so_far();
        let naturals = set_elements(Value::IntSet(IntDomain::Nat)).expect("a bounded set");
        assert_eq!(naturals.len(), 101);
        let integers = set_elements(Value::IntSet(IntDomain::Int)).expect("a bounded set");
        assert_eq!(integers.len(), 201);
        assert!(before.added());
        let warnings = bounded_integer_warnings();
        assert_eq!(warnings.len(), 1, "{warnings:?}");
        assert!(
            warnings[0].starts_with("Nat was enumerated as 0..100"),
            "{warnings:?}"
        );
        before.forget_added();
        assert!(!before.added());
        assert!(bounded_integer_warnings().is_empty());
    }

    #[test]
    fn enumerating_a_finite_set_is_not_noted() {
        reset_bounded_integer_notes();
        let written = Value::set((0..=BOUND).map(Value::Int).collect());
        assert_eq!(set_elements(written).expect("a finite set").len(), 101);
        assert!(bounded_integer_warnings().is_empty());
    }

    #[test]
    fn string_is_not_enumerated() {
        assert!(set_elements(Value::IntSet(IntDomain::String)).is_err());
    }
}
