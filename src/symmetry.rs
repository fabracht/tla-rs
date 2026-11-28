use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{State, Value};

/// A renaming of the elements of the symmetric sets, each element to an element of
/// its own set.
pub type Permutation = BTreeMap<Value, Value>;

pub struct SymmetryConfig {
    symmetric_sets: Vec<BTreeSet<Value>>,
}

impl SymmetryConfig {
    pub fn new() -> Self {
        Self {
            symmetric_sets: Vec::new(),
        }
    }

    /// The symmetric sets of the group `permutations` generate, as a cfg
    /// `SYMMETRY` gives it: its orbits, when the group permutes each of them in
    /// every way (`Permutations(S)`, or a union of them). `None` when it does
    /// not, or when it has more than `limit` elements.
    pub fn symmetric_sets_of(
        permutations: &[Permutation],
        limit: usize,
    ) -> Option<Vec<BTreeSet<Value>>> {
        let elements: BTreeSet<Value> = permutations
            .iter()
            .flat_map(|permutation| permutation.keys().cloned())
            .collect();
        let generators: BTreeSet<Permutation> = permutations
            .iter()
            .map(|permutation| completed(permutation, &elements))
            .collect();
        let orbits = orbits(&generators, &elements);
        let full_order = orbits.iter().try_fold(1usize, |order, orbit| {
            (1..=orbit.len()).try_fold(order, |acc, n| acc.checked_mul(n))
        });
        if full_order == Some(generators.len()) {
            return Some(orbits);
        }
        let order = group_order(&generators, &elements, limit)?;
        (full_order == Some(order)).then_some(orbits)
    }

    pub fn add_symmetric_set(&mut self, elements: BTreeSet<Value>) {
        if elements.len() > 1 {
            self.symmetric_sets.push(elements);
        }
    }

    pub fn is_empty(&self) -> bool {
        self.symmetric_sets.is_empty()
    }

    /// Every renaming that permutes each symmetric set within itself: the group
    /// whose orbits symmetry reduction represents by one state each. `None` when
    /// it has more than `limit` elements.
    pub fn group(&self, limit: usize) -> Option<Vec<Permutation>> {
        let order = self.symmetric_sets.iter().try_fold(1usize, |order, set| {
            (1..=set.len()).try_fold(order, |acc, n| acc.checked_mul(n))
        })?;
        if order > limit {
            return None;
        }
        let mut group = vec![Permutation::new()];
        for set in &self.symmetric_sets {
            let elements: Vec<Value> = set.iter().cloned().collect();
            let arrangements = arrangements(&elements);
            let elements = &elements;
            group = group
                .iter()
                .flat_map(|partial| {
                    arrangements.iter().map(move |images| {
                        let mut renaming = partial.clone();
                        renaming.extend(elements.iter().cloned().zip(images.iter().cloned()));
                        renaming
                    })
                })
                .collect();
        }
        Some(group)
    }

    /// `state` with every element of the symmetric sets renamed by `permutation`.
    pub fn permute(&self, state: &State, permutation: &Permutation) -> State {
        self.apply_mapping(state, permutation)
    }

    pub fn canonicalize<'a>(&self, state: &'a State) -> Cow<'a, State> {
        if self.symmetric_sets.is_empty() {
            return Cow::Borrowed(state);
        }

        let mut result = state.clone();
        for sym_set in &self.symmetric_sets {
            result = self.canonicalize_for_set(&result, sym_set);
        }
        Cow::Owned(result)
    }

    fn canonicalize_for_set(&self, state: &State, sym_set: &BTreeSet<Value>) -> State {
        let ordering = self.compute_element_ordering(state, sym_set);
        let canonical_elements: Vec<_> = sym_set.iter().cloned().collect();

        let mut mapping = BTreeMap::new();
        for (i, original) in ordering.iter().enumerate() {
            if i < canonical_elements.len() {
                mapping.insert(original.clone(), canonical_elements[i].clone());
            }
        }

        self.apply_mapping(state, &mapping)
    }

    fn compute_element_ordering(&self, state: &State, sym_set: &BTreeSet<Value>) -> Vec<Value> {
        let mut seen = BTreeSet::new();
        let mut ordering = Vec::new();

        for value in &state.values {
            self.collect_elements_in_order(value, sym_set, &mut seen, &mut ordering);
        }

        for elem in sym_set {
            if !seen.contains(elem) {
                ordering.push(elem.clone());
            }
        }

        ordering
    }

    fn collect_elements_in_order(
        &self,
        value: &Value,
        sym_set: &BTreeSet<Value>,
        seen: &mut BTreeSet<Value>,
        ordering: &mut Vec<Value>,
    ) {
        if sym_set.contains(value) && !seen.contains(value) {
            seen.insert(value.clone());
            ordering.push(value.clone());
            return;
        }

        match value {
            Value::Set(s) => {
                for elem in s.iter() {
                    self.collect_elements_in_order(elem, sym_set, seen, ordering);
                }
            }
            Value::Fn(f) => {
                let mut entries: Vec<_> = f.iter().collect();
                entries.sort_by(|a, b| b.1.cmp(a.1).then_with(|| a.0.cmp(b.0)));
                for (k, v) in entries {
                    self.collect_elements_in_order(v, sym_set, seen, ordering);
                    self.collect_elements_in_order(k, sym_set, seen, ordering);
                }
            }
            Value::Record(r) => {
                for (k, v) in r.iter() {
                    self.collect_elements_in_order(v, sym_set, seen, ordering);
                    self.collect_elements_in_order(&Value::Str(k.clone()), sym_set, seen, ordering);
                }
            }
            Value::Tuple(t) => {
                for elem in t.iter() {
                    self.collect_elements_in_order(elem, sym_set, seen, ordering);
                }
            }
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::IntSet(_) => {
            }
        }
    }

    fn apply_mapping(&self, state: &State, mapping: &BTreeMap<Value, Value>) -> State {
        let values = state
            .values
            .iter()
            .map(|value| self.apply_mapping_to_value(value, mapping))
            .collect();
        State { values }
    }

    fn apply_mapping_to_value(&self, value: &Value, mapping: &BTreeMap<Value, Value>) -> Value {
        if let Some(mapped) = mapping.get(value) {
            return mapped.clone();
        }

        match value {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::IntSet(_) => {
                value.clone()
            }
            Value::Set(s) => {
                let mapped: BTreeSet<_> = s
                    .iter()
                    .map(|e| self.apply_mapping_to_value(e, mapping))
                    .collect();
                Value::set(mapped)
            }
            Value::Fn(f) => {
                let mapped: BTreeMap<_, _> = f
                    .iter()
                    .map(|(k, v)| {
                        (
                            self.apply_mapping_to_value(k, mapping),
                            self.apply_mapping_to_value(v, mapping),
                        )
                    })
                    .collect();
                Value::func(mapped)
            }
            Value::Record(r) => {
                let mapped: BTreeMap<Value, Value> = r
                    .iter()
                    .map(|(k, v)| {
                        (
                            self.apply_mapping_to_value(&Value::Str(k.clone()), mapping),
                            self.apply_mapping_to_value(v, mapping),
                        )
                    })
                    .collect();
                Value::func(mapped)
            }
            Value::Tuple(t) => {
                let mapped: Vec<_> = t
                    .iter()
                    .map(|e| self.apply_mapping_to_value(e, mapping))
                    .collect();
                Value::tuple(mapped)
            }
        }
    }
}

/// The permutation a member of a cfg `SYMMETRY` set stands for, when it is one
/// `Permutations(S)` gives: a tuple whose `i`-th component is the image of the
/// `i`-th least element of `S`.
pub fn permutation_of(value: &Value) -> Option<Permutation> {
    match value {
        Value::Tuple(images) => {
            let domain: BTreeSet<Value> = images.iter().cloned().collect();
            (domain.len() == images.len())
                .then(|| domain.into_iter().zip(images.iter().cloned()).collect())
        }
        _ => None,
    }
}

/// `permutation` extended by the identity to every element of `elements`.
fn completed(permutation: &Permutation, elements: &BTreeSet<Value>) -> Permutation {
    elements
        .iter()
        .map(|element| {
            let image = permutation.get(element).unwrap_or(element);
            (element.clone(), image.clone())
        })
        .collect()
}

/// The orbits of `elements` under the group `generators` generate.
fn orbits(generators: &BTreeSet<Permutation>, elements: &BTreeSet<Value>) -> Vec<BTreeSet<Value>> {
    let mut orbits: Vec<BTreeSet<Value>> = Vec::new();
    for element in elements {
        if orbits.iter().any(|orbit| orbit.contains(element)) {
            continue;
        }
        let mut orbit = BTreeSet::from([element.clone()]);
        let mut frontier = vec![element.clone()];
        while let Some(current) = frontier.pop() {
            for generator in generators {
                if let Some(image) = generator.get(&current)
                    && orbit.insert(image.clone())
                {
                    frontier.push(image.clone());
                }
            }
        }
        orbits.push(orbit);
    }
    orbits
}

/// The number of elements of the group `generators` generate, `None` when it
/// has more than `limit`.
fn group_order(
    generators: &BTreeSet<Permutation>,
    elements: &BTreeSet<Value>,
    limit: usize,
) -> Option<usize> {
    let identity: Permutation = elements.iter().map(|e| (e.clone(), e.clone())).collect();
    let mut group = BTreeSet::from([identity.clone()]);
    let mut frontier = vec![identity];
    while let Some(current) = frontier.pop() {
        for generator in generators {
            let composed: Permutation = current
                .iter()
                .map(|(element, image)| {
                    let next = generator.get(image).unwrap_or(image);
                    (element.clone(), next.clone())
                })
                .collect();
            if group.insert(composed.clone()) {
                if group.len() > limit {
                    return None;
                }
                frontier.push(composed);
            }
        }
    }
    Some(group.len())
}

/// Every ordering of `elements`.
fn arrangements(elements: &[Value]) -> Vec<Vec<Value>> {
    if elements.is_empty() {
        return vec![Vec::new()];
    }
    (0..elements.len())
        .flat_map(|first| {
            let mut rest = elements.to_vec();
            let head = rest.remove(first);
            arrangements(&rest).into_iter().map(move |mut tail| {
                tail.insert(0, head.clone());
                tail
            })
        })
        .collect()
}

impl Default for SymmetryConfig {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;

    fn str_val(s: &str) -> Value {
        Value::Str(Arc::from(s))
    }

    fn mv(s: &str) -> Value {
        Value::Model(Arc::from(s))
    }

    #[test]
    fn empty_symmetry_returns_same_state() {
        let config = SymmetryConfig::new();
        let state = State {
            values: vec![Value::Int(42)],
        };

        let canonical = config.canonicalize(&state);
        assert_eq!(*canonical, state);
    }

    #[test]
    fn single_element_set_no_change() {
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(BTreeSet::from([str_val("a")]));

        let state = State {
            values: vec![str_val("a")],
        };

        let canonical = config.canonicalize(&state);
        assert_eq!(*canonical, state);
    }

    #[test]
    fn canonicalize_swaps_elements_based_on_first_occurrence() {
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(BTreeSet::from([mv("p1"), mv("p2"), mv("p3")]));

        let mut votes = BTreeMap::new();
        votes.insert(mv("p2"), Value::Int(1));
        votes.insert(mv("p1"), Value::Int(0));
        votes.insert(mv("p3"), Value::Int(0));
        let state = State {
            values: vec![Value::func(votes)],
        };

        let canonical = config.canonicalize(&state);

        let mut expected = BTreeMap::new();
        expected.insert(mv("p1"), Value::Int(1));
        expected.insert(mv("p2"), Value::Int(0));
        expected.insert(mv("p3"), Value::Int(0));
        assert_eq!(
            canonical.values.first(),
            Some(&Value::func(expected)),
            "when the symmetric elements are function KEYS, the traversal order must come \
             from the values — visiting keys in key order would give the same order for \
             every state and reduce nothing"
        );
    }

    #[test]
    fn canonicalize_merges_records_holding_symmetric_values() {
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(BTreeSet::from([mv("p1"), mv("p2")]));

        let rec = |first: &str, second: &str| {
            let mut m = BTreeMap::new();
            m.insert(Arc::from("a"), mv(first));
            m.insert(Arc::from("b"), mv(second));
            State {
                values: vec![Value::record(m)],
            }
        };

        assert_eq!(
            *config.canonicalize(&rec("p1", "p2")),
            *config.canonicalize(&rec("p2", "p1")),
            "these two records are images of each other under the permutation, so they \
             must share a canonical form; ordering the traversal by value rather than by \
             field name loses this"
        );
        assert_eq!(
            *config.canonicalize(&rec("p1", "p1")),
            *config.canonicalize(&rec("p2", "p2"))
        );
    }

    #[test]
    fn canonicalize_produces_identical_states_for_symmetric_inputs() {
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(BTreeSet::from([str_val("a"), str_val("b")]));

        let state1 = State {
            values: vec![str_val("a")],
        };
        let state2 = State {
            values: vec![str_val("b")],
        };

        let c1 = config.canonicalize(&state1);
        let c2 = config.canonicalize(&state2);

        assert_eq!(c1, c2);
    }

    #[test]
    fn canonicalize_handles_nested_structures() {
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(BTreeSet::from([str_val("x"), str_val("y")]));

        let inner_set = BTreeSet::from([str_val("y")]);
        let state = State {
            values: vec![Value::set(inner_set)],
        };

        let canonical = config.canonicalize(&state);

        if let Some(Value::Set(s)) = canonical.values.first() {
            assert!(s.contains(&str_val("x")));
            assert!(!s.contains(&str_val("y")));
        } else {
            panic!("expected Set value");
        }
    }

    #[test]
    fn group_holds_every_renaming_of_each_set() {
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set([mv("a"), mv("b"), mv("c")].into_iter().collect());
        config.add_symmetric_set([mv("x"), mv("y")].into_iter().collect());
        let group = config.group(100).expect("12 renamings");
        assert_eq!(group.len(), 12);
        let distinct: BTreeSet<_> = group.iter().collect();
        assert_eq!(distinct.len(), 12, "no renaming repeats");
        assert!(
            group.iter().all(|p| p.len() == 5),
            "each renames all five elements"
        );
        assert!(
            group
                .iter()
                .all(|p| p[&mv("x")] != mv("a") && p[&mv("a")] != mv("x")),
            "elements stay within their own set"
        );
        assert!(config.group(11).is_none(), "more than the limit");
    }

    #[test]
    fn permute_renames_elements_wherever_they_occur() {
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set([mv("a"), mv("b")].into_iter().collect());
        let swap: Permutation = [(mv("a"), mv("b")), (mv("b"), mv("a"))]
            .into_iter()
            .collect();
        let state = State {
            values: vec![mv("a"), Value::tuple(vec![mv("b"), str_val("a")])],
        };
        let renamed = config.permute(&state, &swap);
        assert_eq!(renamed.values[0], mv("b"));
        assert_eq!(renamed.values[1], Value::tuple(vec![mv("a"), str_val("a")]));
    }
}
