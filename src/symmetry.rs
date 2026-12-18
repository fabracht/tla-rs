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

    pub fn add_symmetric_set(&mut self, elements: BTreeSet<Value>) {
        if elements.len() > 1 {
            self.symmetric_sets.push(elements);
        }
    }

    /// This symmetry without the sets no state of `states` holds an element of:
    /// every permutation of such a set leaves every state, and every renaming of
    /// one, as it is, so the group without it renames `states` into the same
    /// states, and it may be far smaller. A set with an element held is kept whole.
    pub fn restricted_to<'a>(&self, states: impl IntoIterator<Item = &'a State>) -> Self {
        let members: BTreeSet<Value> = self.symmetric_sets.iter().flatten().cloned().collect();
        let mut held = BTreeSet::new();
        for state in states {
            for value in &state.values {
                collect_members(value, &members, &mut held);
            }
        }
        let mut restricted = Self::new();
        for set in self
            .symmetric_sets
            .iter()
            .filter(|set| !set.is_disjoint(&held))
        {
            restricted.add_symmetric_set(set.clone());
        }
        restricted
    }

    pub fn is_empty(&self) -> bool {
        self.symmetric_sets.is_empty()
    }

    /// Every renaming that permutes each symmetric set within itself: the group
    /// whose orbits symmetry reduction represents by one state each. `None` when
    /// it has more than `limit` elements.
    pub fn order(&self) -> Option<usize> {
        self.symmetric_sets.iter().try_fold(1usize, |order, set| {
            (1..=set.len()).try_fold(order, |acc, n| acc.checked_mul(n))
        })
    }

    pub fn group(&self, limit: usize) -> Option<Vec<Permutation>> {
        let order = self.order()?;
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

    /// The representative of `state`'s orbit under every renaming that permutes
    /// each symmetric set within itself: two states get the same one exactly when
    /// some renaming maps one to the other, as TLC's SYMMETRY.
    ///
    /// The elements are first split into classes by a renaming-invariant refinement
    /// (each element's view of the state, with itself marked and every other element
    /// replaced by its class, until no class splits), the classes are placed in order,
    /// and the least image over the arrangements of each class within its places is
    /// the representative. Elements the state does not hold all look alike and any
    /// arrangement of them gives the same image, so only one is tried.
    pub fn canonicalize<'a>(&self, state: &'a State) -> Cow<'a, State> {
        if self.symmetric_sets.is_empty() {
            return Cow::Borrowed(state);
        }
        let classes = self.refined_classes(state);
        let mut mappings = vec![Permutation::new()];
        for (set_index, set) in self.symmetric_sets.iter().enumerate() {
            let mut ranked: Vec<(&Rank, &Value)> = classes
                .iter()
                .filter(|(_, rank)| rank.set == set_index)
                .map(|(element, rank)| (rank, element))
                .collect();
            ranked.sort();
            let mut places = set.iter();
            for block in ranked.chunk_by(|left, right| left.0 == right.0) {
                let block_places: Vec<Value> = places.by_ref().take(block.len()).cloned().collect();
                let elements: Vec<Value> = block
                    .iter()
                    .map(|(_, element)| (*element).clone())
                    .collect();
                let orders = if block[0].0.absent {
                    vec![elements]
                } else {
                    self.distinct_orders(state, &elements)
                };
                mappings = mappings
                    .iter()
                    .flat_map(|partial| {
                        orders.iter().map(|order| {
                            let mut mapping = partial.clone();
                            mapping.extend(order.iter().cloned().zip(block_places.iter().cloned()));
                            mapping
                        })
                    })
                    .collect();
            }
        }
        let least = mappings
            .iter()
            .map(|mapping| self.apply_mapping(state, mapping))
            .min_by(|left, right| left.values.cmp(&right.values));
        match least {
            Some(representative) => Cow::Owned(representative),
            None => Cow::Borrowed(state),
        }
    }

    /// The orderings of `elements` that can give different images of `state`:
    /// elements whose swap leaves `state` as it is are interchangeable (swaps that
    /// fix a state compose, so this splits `elements` into groups), and orderings
    /// that differ only within such a group rename `state` alike, so one of them is
    /// kept.
    fn distinct_orders(&self, state: &State, elements: &[Value]) -> Vec<Vec<Value>> {
        let mut groups: Vec<Vec<Value>> = Vec::new();
        for element in elements {
            let interchangeable = groups.iter().position(|group| {
                let swap: Permutation = [
                    (group[0].clone(), element.clone()),
                    (element.clone(), group[0].clone()),
                ]
                .into_iter()
                .collect();
                self.apply_mapping(state, &swap) == *state
            });
            match interchangeable {
                Some(index) => groups[index].push(element.clone()),
                None => groups.push(vec![element.clone()]),
            }
        }
        let labels: Vec<usize> = groups
            .iter()
            .enumerate()
            .flat_map(|(index, group)| std::iter::repeat_n(index, group.len()))
            .collect();
        distinct_arrangements(labels)
            .into_iter()
            .map(|sequence| {
                let mut next = vec![0usize; groups.len()];
                sequence
                    .into_iter()
                    .filter_map(|label| {
                        let element = groups.get(label)?.get(*next.get(label)?)?.clone();
                        next[label] += 1;
                        Some(element)
                    })
                    .collect()
            })
            .collect()
    }

    /// Each element of the symmetric sets with its class: elements of one set share
    /// a class until their views of `state` differ. The classes are preserved by
    /// every renaming, so the order of their ranks is too.
    fn refined_classes(&self, state: &State) -> BTreeMap<Value, Rank> {
        let mut held = BTreeSet::new();
        let members: BTreeSet<Value> = self.symmetric_sets.iter().flatten().cloned().collect();
        for value in &state.values {
            collect_members(value, &members, &mut held);
        }
        let mut classes: BTreeMap<Value, Rank> = self
            .symmetric_sets
            .iter()
            .enumerate()
            .flat_map(|(set_index, set)| {
                let held = &held;
                set.iter().map(move |element| {
                    (
                        element.clone(),
                        Rank {
                            set: set_index,
                            absent: !held.contains(element),
                            class: 0,
                        },
                    )
                })
            })
            .collect();
        let mut class_count = classes.values().collect::<BTreeSet<_>>().len();
        loop {
            let views: BTreeMap<&Value, (Rank, Vec<Shape>)> = classes
                .iter()
                .map(|(element, rank)| {
                    let view = state
                        .values
                        .iter()
                        .map(|value| shape(value, element, &classes))
                        .collect();
                    (element, (rank.clone(), view))
                })
                .collect();
            let ordered: BTreeSet<&(Rank, Vec<Shape>)> = views.values().collect();
            let rank_of: BTreeMap<&(Rank, Vec<Shape>), usize> = ordered
                .iter()
                .enumerate()
                .map(|(position, view)| (*view, position))
                .collect();
            let refined: BTreeMap<Value, Rank> = views
                .iter()
                .map(|(element, view)| {
                    let class = rank_of.get(view).copied().unwrap_or_default();
                    (
                        (*element).clone(),
                        Rank {
                            class,
                            ..view.0.clone()
                        },
                    )
                })
                .collect();
            let refined_count = ordered.len();
            classes = refined;
            if refined_count == class_count {
                return classes;
            }
            class_count = refined_count;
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

/// The elements of `members` that `value` holds, at any depth, added to `held`.
fn collect_members(value: &Value, members: &BTreeSet<Value>, held: &mut BTreeSet<Value>) {
    if members.contains(value) {
        held.insert(value.clone());
        return;
    }
    match value {
        Value::Set(s) => s.iter().for_each(|e| collect_members(e, members, held)),
        Value::Fn(f) => f.iter().for_each(|(k, v)| {
            collect_members(k, members, held);
            collect_members(v, members, held);
        }),
        Value::Record(r) => r
            .iter()
            .for_each(|(_, v)| collect_members(v, members, held)),
        Value::Tuple(t) => t.iter().for_each(|e| collect_members(e, members, held)),
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::IntSet(_) => {}
    }
}

/// The class of an element of a symmetric set: its set, whether the state lacks
/// it, and its place among the classes of the last refinement.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Rank {
    set: usize,
    absent: bool,
    class: usize,
}

/// A value as one element sees it: itself as `Focus`, every other element of the
/// symmetric sets as its class, and sets and functions as sorted collections, so
/// renaming the state and the element together leaves it unchanged.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Shape {
    Focus,
    Member(Rank),
    Leaf(Value),
    Set(Vec<Shape>),
    Fn(Vec<(Shape, Shape)>),
    Record(Vec<(Shape, Shape)>),
    Tuple(Vec<Shape>),
}

fn shape(value: &Value, focus: &Value, classes: &BTreeMap<Value, Rank>) -> Shape {
    if value == focus {
        return Shape::Focus;
    }
    if let Some(rank) = classes.get(value) {
        return Shape::Member(rank.clone());
    }
    match value {
        Value::Set(s) => {
            let mut shapes: Vec<Shape> = s.iter().map(|e| shape(e, focus, classes)).collect();
            shapes.sort();
            Shape::Set(shapes)
        }
        Value::Fn(f) => {
            let mut pairs: Vec<(Shape, Shape)> = f
                .iter()
                .map(|(k, v)| (shape(k, focus, classes), shape(v, focus, classes)))
                .collect();
            pairs.sort();
            Shape::Fn(pairs)
        }
        Value::Record(r) => {
            let mut pairs: Vec<(Shape, Shape)> = r
                .iter()
                .map(|(k, v)| {
                    (
                        shape(&Value::Str(k.clone()), focus, classes),
                        shape(v, focus, classes),
                    )
                })
                .collect();
            pairs.sort();
            Shape::Record(pairs)
        }
        Value::Tuple(t) => Shape::Tuple(t.iter().map(|e| shape(e, focus, classes)).collect()),
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::IntSet(_) => {
            Shape::Leaf(value.clone())
        }
    }
}

/// Every distinct ordering of the multiset `labels`, which must be sorted.
fn distinct_arrangements(mut labels: Vec<usize>) -> Vec<Vec<usize>> {
    let mut orders = vec![labels.clone()];
    loop {
        let Some(pivot) = (1..labels.len()).rev().find(|&i| labels[i - 1] < labels[i]) else {
            return orders;
        };
        let Some(successor) = (pivot..labels.len())
            .rev()
            .find(|&j| labels[j] > labels[pivot - 1])
        else {
            return orders;
        };
        labels.swap(pivot - 1, successor);
        labels[pivot..].reverse();
        orders.push(labels.clone());
    }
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
    fn canonicalize_merges_functions_keyed_by_symmetric_elements() {
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(BTreeSet::from([mv("p1"), mv("p2"), mv("p3")]));
        let votes = |one: &str| State {
            values: vec![Value::func(
                ["p1", "p2", "p3"]
                    .into_iter()
                    .map(|p| (mv(p), Value::Int(i64::from(p == one))))
                    .collect(),
            )],
        };
        assert_eq!(
            *config.canonicalize(&votes("p1")),
            *config.canonicalize(&votes("p2"))
        );
        assert_eq!(
            *config.canonicalize(&votes("p2")),
            *config.canonicalize(&votes("p3"))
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

    fn functions(domain: &[Value], range: &[Value]) -> Vec<Value> {
        domain
            .iter()
            .fold(vec![BTreeMap::new()], |partials, key| {
                partials
                    .iter()
                    .flat_map(|partial| {
                        range.iter().map(move |value| {
                            let mut extended = partial.clone();
                            extended.insert(key.clone(), value.clone());
                            extended
                        })
                    })
                    .collect()
            })
            .into_iter()
            .map(Value::func)
            .collect()
    }

    fn orbit_representative(config: &SymmetryConfig, state: &State) -> Vec<Value> {
        config
            .group(usize::MAX)
            .expect("small group")
            .iter()
            .map(|permutation| config.permute(state, permutation).values)
            .min()
            .expect("the group holds the identity")
    }

    fn assert_one_canonical_form_per_orbit(config: &SymmetryConfig, states: &[State]) {
        let group = config.group(usize::MAX).expect("small group");
        for state in states {
            let canonical = config.canonicalize(state);
            assert!(
                group
                    .iter()
                    .any(|permutation| config.permute(state, permutation) == *canonical),
                "the canonical form of {state:?} is not one of its renamings"
            );
            for permutation in &group {
                assert_eq!(
                    *config.canonicalize(&config.permute(state, permutation)),
                    *canonical,
                    "{state:?} and its renaming by {permutation:?} are one state"
                );
            }
        }
        let orbits: BTreeSet<Vec<Value>> = states
            .iter()
            .map(|state| orbit_representative(config, state))
            .collect();
        let canonical: BTreeSet<Vec<Value>> = states
            .iter()
            .map(|state| config.canonicalize(state).into_owned().values)
            .collect();
        assert_eq!(canonical.len(), orbits.len());
    }

    #[test]
    fn function_on_the_set_and_an_element_get_one_form_per_orbit() {
        let set = [mv("a"), mv("b"), mv("c")];
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(set.iter().cloned().collect());
        let states: Vec<State> = functions(&set, &[Value::Int(0), Value::Int(1)])
            .into_iter()
            .flat_map(|f| {
                set.iter().map(move |owner| State {
                    values: vec![f.clone(), owner.clone()],
                })
            })
            .collect();
        assert_one_canonical_form_per_orbit(&config, &states);
        let canonical: BTreeSet<Vec<Value>> = states
            .iter()
            .map(|state| config.canonicalize(state).into_owned().values)
            .collect();
        assert_eq!(
            canonical.len(),
            6,
            "four counts of ones, and the owner on a one or a zero where both exist"
        );
    }

    #[test]
    fn function_from_the_set_to_itself_gets_one_form_per_orbit() {
        let set = [mv("a"), mv("b"), mv("c"), mv("d")];
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(set.iter().cloned().collect());
        let states: Vec<State> = functions(&set, &set)
            .into_iter()
            .map(|f| State { values: vec![f] })
            .collect();
        assert_one_canonical_form_per_orbit(&config, &states);
    }

    #[test]
    fn functions_between_two_symmetric_sets_get_one_form_per_orbit() {
        let nodes = [mv("n1"), mv("n2"), mv("n3")];
        let data = [mv("d1"), mv("d2")];
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(nodes.iter().cloned().collect());
        config.add_symmetric_set(data.iter().cloned().collect());
        let states: Vec<State> = functions(&nodes, &data)
            .into_iter()
            .flat_map(|f| {
                data.iter().map(move |memory| State {
                    values: vec![f.clone(), memory.clone()],
                })
            })
            .collect();
        assert_one_canonical_form_per_orbit(&config, &states);
    }
}
