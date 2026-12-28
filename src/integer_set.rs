//! Infinite sets of integers, represented exactly.
//!
//! `Nat`, `Int` and finite sets are closed under union, intersection and
//! difference once a set is written as its negative and its natural part, each
//! finite or missing finitely many integers, and the finitely many members that
//! are not integers (`Nat \cup {NoVal}`). The representation is unique, so equal
//! sets are equal values.

use std::collections::BTreeSet;
use std::sync::Arc;

use crate::ast::{IntDomain, Value};
use crate::checker::format_value;

/// The negative or the natural integers in a set.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Part {
    Only(BTreeSet<i64>),
    AllExcept(BTreeSet<i64>),
}

impl Part {
    fn none() -> Self {
        Part::Only(BTreeSet::new())
    }

    fn all() -> Self {
        Part::AllExcept(BTreeSet::new())
    }

    fn contains(&self, n: i64) -> bool {
        match self {
            Part::Only(members) => members.contains(&n),
            Part::AllExcept(missing) => !missing.contains(&n),
        }
    }

    fn complement(&self) -> Self {
        match self {
            Part::Only(members) => Part::AllExcept(members.clone()),
            Part::AllExcept(missing) => Part::Only(missing.clone()),
        }
    }

    fn intersection(&self, other: &Part) -> Self {
        match (self, other) {
            (Part::Only(a), Part::Only(b)) => Part::Only(a & b),
            (Part::Only(members), Part::AllExcept(missing))
            | (Part::AllExcept(missing), Part::Only(members)) => Part::Only(members - missing),
            (Part::AllExcept(a), Part::AllExcept(b)) => Part::AllExcept(a | b),
        }
    }

    fn union(&self, other: &Part) -> Self {
        self.complement()
            .intersection(&other.complement())
            .complement()
    }

    fn difference(&self, other: &Part) -> Self {
        self.intersection(&other.complement())
    }

    fn finite(&self) -> Option<&BTreeSet<i64>> {
        match self {
            Part::Only(members) => Some(members),
            Part::AllExcept(_) => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IntegerSet {
    negatives: Part,
    naturals: Part,
    others: Arc<BTreeSet<Value>>,
}

impl IntegerSet {
    /// The set `value` is, unless it is `STRING` or not a set.
    pub fn of(value: &Value) -> Option<Self> {
        let whole = |negatives, naturals| IntegerSet {
            negatives,
            naturals,
            others: Arc::default(),
        };
        match value {
            Value::IntSet(IntDomain::Nat) => Some(whole(Part::none(), Part::all())),
            Value::IntSet(IntDomain::Int) => Some(whole(Part::all(), Part::all())),
            Value::InfiniteSet(set) => Some((**set).clone()),
            Value::Set(elements) => {
                let integers = |negative: bool| {
                    Part::Only(
                        elements
                            .iter()
                            .filter_map(|element| match element {
                                Value::Int(n) if (*n < 0) == negative => Some(*n),
                                _ => None,
                            })
                            .collect(),
                    )
                };
                Some(IntegerSet {
                    negatives: integers(true),
                    naturals: integers(false),
                    others: Arc::new(
                        elements
                            .iter()
                            .filter(|element| !matches!(element, Value::Int(_)))
                            .cloned()
                            .collect(),
                    ),
                })
            }
            _ => None,
        }
    }

    /// The value of the set: a finite set, `Nat`, `Int` or another infinite set.
    pub fn into_value(self) -> Value {
        if let (Some(negatives), Some(naturals)) = (self.negatives.finite(), self.naturals.finite())
        {
            return Value::set(
                negatives
                    .iter()
                    .chain(naturals)
                    .map(|n| Value::Int(*n))
                    .chain(self.others.iter().cloned())
                    .collect(),
            );
        }
        if self.others.is_empty() && self.naturals == Part::all() {
            if self.negatives == Part::none() {
                return Value::IntSet(IntDomain::Nat);
            }
            if self.negatives == Part::all() {
                return Value::IntSet(IntDomain::Int);
            }
        }
        Value::InfiniteSet(Arc::new(self))
    }

    fn combined(&self, other: &Self, parts: fn(&Part, &Part) -> Part, others: Members) -> Self {
        IntegerSet {
            negatives: parts(&self.negatives, &other.negatives),
            naturals: parts(&self.naturals, &other.naturals),
            others: Arc::new(others(&self.others, &other.others)),
        }
    }

    pub fn union(&self, other: &Self) -> Self {
        self.combined(other, Part::union, |a, b| a | b)
    }

    pub fn intersection(&self, other: &Self) -> Self {
        self.combined(other, Part::intersection, |a, b| a & b)
    }

    pub fn difference(&self, other: &Self) -> Self {
        self.combined(other, Part::difference, |a, b| a - b)
    }

    pub fn is_subset(&self, other: &Self) -> bool {
        let rest = self.difference(other);
        rest.negatives == Part::none() && rest.naturals == Part::none() && rest.others.is_empty()
    }

    /// How many values it lists: members, or those missing from the integers.
    pub(crate) fn listed(&self) -> usize {
        let of_part = |part: &Part| match part {
            Part::Only(listed) | Part::AllExcept(listed) => listed.len(),
        };
        of_part(&self.negatives) + of_part(&self.naturals) + self.others.len()
    }

    pub fn contains_integer(&self, n: i64) -> bool {
        if n < 0 {
            self.negatives.contains(n)
        } else {
            self.naturals.contains(n)
        }
    }

    /// The members that are not integers.
    pub fn others(&self) -> &Arc<BTreeSet<Value>> {
        &self.others
    }

    /// The set with the members that are not integers replaced by `others`.
    pub fn with_others(&self, others: BTreeSet<Value>) -> Self {
        IntegerSet {
            negatives: self.negatives.clone(),
            naturals: self.naturals.clone(),
            others: Arc::new(others),
        }
    }

    /// The members of a finite part, and those of an infinite part within `bound`
    /// of 0.
    pub fn members_within(&self, bound: i64) -> BTreeSet<Value> {
        let part = |part: &Part, range: std::ops::RangeInclusive<i64>| -> Vec<i64> {
            match part {
                Part::Only(members) => members.iter().copied().collect(),
                Part::AllExcept(missing) => range.filter(|n| !missing.contains(n)).collect(),
            }
        };
        part(&self.negatives, -bound..=-1)
            .into_iter()
            .chain(part(&self.naturals, 0..=bound))
            .map(Value::Int)
            .chain(self.others.iter().cloned())
            .collect()
    }
}

type Members = fn(&BTreeSet<Value>, &BTreeSet<Value>) -> BTreeSet<Value>;

/// An infinite set as `(base \ missing) \cup added`, `base` being `Nat`, `Int` or
/// `Int \ Nat`.
pub struct Description {
    pub base: &'static str,
    pub missing: BTreeSet<Value>,
    pub added: BTreeSet<Value>,
}

const NEGATIVES: &str = "(Int \\ Nat)";

impl IntegerSet {
    /// The set `(base \ missing) \cup added`, `None` for another `base` than a
    /// [`Description`] has.
    pub fn described(base: &str, missing: Value, added: Value) -> Option<Self> {
        let (negatives, naturals) = match base {
            "Nat" => (Part::none(), Part::all()),
            "Int" => (Part::all(), Part::all()),
            NEGATIVES => (Part::all(), Part::none()),
            _ => return None,
        };
        let base = IntegerSet {
            negatives,
            naturals,
            others: Arc::default(),
        };
        Some(
            base.difference(&IntegerSet::of(&missing)?)
                .union(&IntegerSet::of(&added)?),
        )
    }

    pub fn describe(&self) -> Description {
        let infinite = |part: &Part| part.finite().is_none();
        let base = match (infinite(&self.negatives), infinite(&self.naturals)) {
            (true, true) => "Int",
            (true, false) => NEGATIVES,
            _ => "Nat",
        };
        let mut missing = BTreeSet::new();
        let mut added = BTreeSet::clone(&self.others);
        for part in [&self.negatives, &self.naturals] {
            let (listed, integers) = match part {
                Part::Only(members) => (&mut added, members),
                Part::AllExcept(excluded) => (&mut missing, excluded),
            };
            listed.extend(integers.iter().map(|n| Value::Int(*n)));
        }
        Description {
            base,
            missing,
            added,
        }
    }
}

impl std::fmt::Display for IntegerSet {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Description {
            base,
            missing,
            added,
        } = self.describe();
        let listed = |set: BTreeSet<Value>| format_value(&Value::set(set));
        match (missing.is_empty(), added.is_empty()) {
            (true, true) => write!(f, "{base}"),
            (false, true) => write!(f, "{base} \\ {}", listed(missing)),
            (true, false) => write!(f, "{base} \\cup {}", listed(added)),
            (false, false) => write!(f, "({base} \\ {}) \\cup {}", listed(missing), listed(added)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const NAT: Value = Value::IntSet(IntDomain::Nat);
    const INT: Value = Value::IntSet(IntDomain::Int);

    fn of(value: &Value) -> IntegerSet {
        IntegerSet::of(value).expect("a set of integers")
    }

    fn finite(elements: &[i64]) -> Value {
        Value::set(elements.iter().map(|n| Value::Int(*n)).collect())
    }

    #[test]
    fn combinations_with_a_finite_side_are_finite() {
        assert_eq!(
            of(&NAT)
                .intersection(&of(&finite(&[-5, 1000])))
                .into_value(),
            finite(&[1000])
        );
        assert_eq!(
            of(&finite(&[-5, 1000])).difference(&of(&NAT)).into_value(),
            finite(&[-5])
        );
        assert_eq!(of(&NAT).difference(&of(&INT)).into_value(), finite(&[]));
    }

    #[test]
    fn equal_sets_are_equal_values() {
        assert_eq!(of(&NAT).union(&of(&finite(&[1000]))).into_value(), NAT);
        assert_eq!(of(&INT).intersection(&of(&NAT)).into_value(), NAT);
        let negatives = of(&INT).difference(&of(&NAT));
        assert_eq!(negatives.union(&of(&NAT)).into_value(), INT);
        let positive = of(&NAT).difference(&of(&finite(&[0])));
        assert_ne!(positive.clone().into_value(), NAT);
        assert_eq!(positive.union(&of(&finite(&[0]))).into_value(), NAT);
    }

    #[test]
    fn inclusion_is_exact() {
        assert!(of(&NAT).is_subset(&of(&INT)));
        assert!(!of(&INT).is_subset(&of(&NAT)));
        let hundred: Vec<i64> = (0..=100).collect();
        assert!(!of(&NAT).is_subset(&of(&finite(&hundred))));
        assert!(of(&finite(&hundred)).is_subset(&of(&NAT)));
    }

    #[test]
    fn infinite_sets_are_written_from_nat_and_int() {
        let model = Value::set([Value::Model(Arc::from("NoVal"))].into());
        let shown = |set: IntegerSet| set.to_string();
        assert_eq!(shown(of(&NAT).difference(&of(&finite(&[0])))), "Nat \\ {0}");
        assert_eq!(shown(of(&INT).difference(&of(&NAT))), "(Int \\ Nat)");
        assert_eq!(
            shown(of(&NAT).difference(&of(&finite(&[0]))).union(&of(&model))),
            "(Nat \\ {0}) \\cup {NoVal}"
        );
    }

    #[test]
    fn members_within_a_bound_keep_the_finite_part() {
        let set = of(&NAT)
            .difference(&of(&finite(&[1])))
            .union(&of(&finite(&[-1000])));
        assert_eq!(Value::set(set.members_within(3)), finite(&[-1000, 0, 2, 3]));
    }
}
