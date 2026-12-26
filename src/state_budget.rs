//! A limit on what a search holds in memory: the number of its states, and the bytes of
//! their values and steps.

use std::cell::Cell;
use std::collections::HashSet;
use std::mem::size_of;
use std::sync::Arc;

use indexmap::IndexSet;

use crate::ast::{State, Transition, Value};
use crate::eval::{Observed, Successors};
use crate::export::EdgeList;

/// How much a search may hold.
#[derive(Debug)]
pub(crate) struct StateLimits {
    pub(crate) states: usize,
    /// The limit of [`HeldStates::bytes`].
    pub(crate) bytes: usize,
    /// The limit that ended the search.
    pub(crate) reached: Cell<Option<ReachedLimit>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ReachedLimit {
    States,
    Bytes,
}

/// What a search holds.
#[derive(Default)]
pub(crate) struct HeldStates {
    measured: usize,
    shared: HashSet<usize>,
    /// An estimate of the memory of the states, a part that several values share counted
    /// once, and of the steps between them.
    pub(crate) bytes: usize,
}

/// The values that a node of a `BTreeSet` or `BTreeMap` has room for.
const NODE_ENTRIES: usize = 11;

/// The entries that a node holds at least, but for a tree of one node.
const LEAST_NODE_ENTRIES: usize = 5;

/// The counters and the length next to what an `Arc` or a node holds.
const HEADER: usize = 32;

/// A set or function that is not listed, whose expression and names are not measured.
const UNLISTED: usize = 1024;

fn tree(entries: usize, entry: usize) -> usize {
    let nodes = entries.div_ceil(LEAST_NODE_ENTRIES).max(1);
    HEADER + nodes * (HEADER + NODE_ENTRIES * entry)
}

impl HeldStates {
    /// Counts the states added to `states` since the last call.
    pub(crate) fn measure(&mut self, states: &IndexSet<State>) {
        for state in states.iter().skip(self.measured) {
            self.add_state(state);
        }
        self.measured = states.len();
    }

    pub(crate) fn add_state(&mut self, state: &State) {
        self.bytes += 2 * HEADER + state.values.len() * size_of::<Value>();
        state.values.iter().for_each(|value| self.add_parts(value));
    }

    pub(crate) fn add_steps(&mut self, steps: &EdgeList) {
        self.bytes += std::mem::size_of_val(steps.as_slice());
    }

    /// The limit that these states exceed together with `others`.
    pub(crate) fn exceeded(&self, others: usize, limits: &StateLimits) -> Option<ReachedLimit> {
        if self.measured > limits.states {
            Some(ReachedLimit::States)
        } else {
            (self.bytes + others > limits.bytes).then_some(ReachedLimit::Bytes)
        }
    }

    /// Counts what `value` refers to.
    fn add_parts(&mut self, value: &Value) {
        match value {
            Value::Set(elements) => {
                if self.is_new(elements) {
                    self.bytes += tree(elements.len(), size_of::<Value>());
                    elements.iter().for_each(|element| self.add_parts(element));
                }
            }
            Value::Fn(entries) => {
                if self.is_new(entries) {
                    self.bytes += tree(entries.len(), 2 * size_of::<Value>());
                    for (key, value) in entries.iter() {
                        self.add_parts(key);
                        self.add_parts(value);
                    }
                }
            }
            Value::Record(fields) => {
                if self.is_new(fields) {
                    self.bytes += tree(fields.len(), size_of::<(Arc<str>, Value)>());
                    fields.values().for_each(|value| self.add_parts(value));
                }
            }
            Value::Tuple(elements) => {
                if self.is_new(elements) {
                    self.bytes += HEADER + elements.len() * size_of::<Value>();
                    elements.iter().for_each(|element| self.add_parts(element));
                }
            }
            Value::Str(text) | Value::Model(text) => {
                if self.is_new(text) {
                    self.bytes += HEADER + text.len();
                }
            }
            Value::InfiniteSet(set) => self.add_unlisted(set),
            Value::LazySet(set) => self.add_unlisted(set),
            Value::LazyFn(function) => self.add_unlisted(function),
            Value::Bool(_) | Value::Int(_) | Value::IntSet(_) => {}
        }
    }

    fn add_unlisted<T>(&mut self, shared: &Arc<T>) {
        if self.is_new(shared) {
            self.bytes += UNLISTED;
        }
    }

    fn is_new<T: ?Sized>(&mut self, shared: &Arc<T>) -> bool {
        self.shared.insert(Arc::as_ptr(shared).cast::<()>().addr())
    }
}

/// The successors of one state, as they are produced. One that equals an earlier one is
/// dropped, so that the search holds each once.
#[derive(Default)]
pub(crate) struct Produced {
    held: HeldStates,
    distinct: HashSet<Transition>,
    first_generated_at: Vec<usize>,
    generated: usize,
}

impl Produced {
    /// Whether to keep `transition`, or to stop since it exceeds `limits` together with
    /// what the search holds.
    pub(crate) fn observe(
        &mut self,
        transition: &Transition,
        search: &HeldStates,
        limits: &StateLimits,
    ) -> Observed {
        self.generated += 1;
        if !self.distinct.insert(transition.clone()) {
            return Observed::Drop;
        }
        self.first_generated_at.push(self.generated - 1);
        self.held.add_state(&transition.state);
        limits.reached.set(search.exceeded(self.held.bytes, limits));
        match limits.reached.get() {
            Some(_) => Observed::Stop,
            None => Observed::Keep,
        }
    }

    /// `successors` with the ones that were dropped counted.
    pub(crate) fn count_dropped(self, successors: Successors) -> Successors {
        if self.generated == 0 {
            return successors;
        }
        Successors {
            transitions: successors.transitions,
            first_generated_at: self.first_generated_at,
            generated: self.generated,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn limits(states: usize, bytes: usize) -> StateLimits {
        StateLimits {
            states,
            bytes,
            reached: Cell::new(None),
        }
    }

    fn held(values: impl Fn(i64) -> Vec<Value>) -> HeldStates {
        let states: IndexSet<State> = (0..10).map(|n| State { values: values(n) }).collect();
        let mut held = HeldStates::default();
        held.measure(&states);
        held.measure(&states);
        held
    }

    #[test]
    fn a_shared_value_is_counted_once() {
        let shared = Value::tuple(vec![Value::Bool(true); 1000]);
        let one = held(|n| vec![Value::Int(n), shared.clone()]);
        let ten = held(|n| vec![Value::Int(n), Value::tuple(vec![Value::Bool(true); 1000])]);
        let sequence = 1000 * size_of::<Value>();
        assert!(
            (sequence..2 * sequence).contains(&one.bytes),
            "{}",
            one.bytes
        );
        assert!(ten.bytes > 10 * sequence, "{}", ten.bytes);
    }

    #[test]
    fn equal_successors_are_kept_and_measured_once() {
        let successor = |n: i64| Transition {
            state: State {
                values: vec![Value::Int(n), Value::tuple(vec![Value::Bool(true); 1000])],
            },
            action: None,
        };
        let sequence = 1000 * size_of::<Value>();
        let limits = limits(10, 3 * sequence);
        let search = HeldStates::default();
        let mut produced = Produced::default();
        let answers = [1, 1, 2, 1, 2, 3].map(|n| produced.observe(&successor(n), &search, &limits));
        assert_eq!(
            answers,
            [
                Observed::Keep,
                Observed::Drop,
                Observed::Keep,
                Observed::Drop,
                Observed::Drop,
                Observed::Stop
            ]
        );
        assert_eq!(limits.reached.get(), Some(ReachedLimit::Bytes));
        let counted = produced.count_dropped(Successors {
            transitions: [1, 2, 3].map(successor).to_vec(),
            first_generated_at: vec![0, 1, 2],
            generated: 3,
        });
        assert_eq!(counted.first_generated_at, [0, 2, 5]);
        assert_eq!(counted.generated, 6);
    }

    #[test]
    fn a_text_counts_by_its_length() {
        let texts = held(|n| vec![Value::Str(format!("{n}{}", "a".repeat(5000)).into())]);
        assert!(texts.bytes > 50_000, "{}", texts.bytes);
    }

    #[test]
    fn the_limit_that_is_exceeded_is_named() {
        let states = held(|n| vec![Value::Int(n)]);
        assert_eq!(
            states.exceeded(0, &limits(9, 100_000)),
            Some(ReachedLimit::States)
        );
        assert_eq!(states.exceeded(0, &limits(10, 100_000)), None);
        assert_eq!(
            states.exceeded(100_000, &limits(10, 100_000)),
            Some(ReachedLimit::Bytes)
        );
    }
}
