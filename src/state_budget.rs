//! A limit on what a search holds in memory: the number of its states, and the size of
//! their values and steps.

use std::collections::HashSet;
use std::sync::Arc;

use indexmap::IndexSet;

use crate::ast::{State, Value};
use crate::export::EdgeList;

/// How much a search may hold.
#[derive(Debug, Clone, Copy)]
pub(crate) struct StateLimits {
    pub(crate) states: usize,
    /// The limit of [`HeldStates::size`].
    pub(crate) size: usize,
}

/// What a search holds.
#[derive(Default)]
pub(crate) struct HeldStates {
    measured: usize,
    shared: HashSet<usize>,
    /// The parts of the values of the states, a part that several values share counted
    /// once, and the steps between the states.
    pub(crate) size: usize,
}

impl HeldStates {
    /// Counts the states added to `states` since the last call.
    pub(crate) fn measure(&mut self, states: &IndexSet<State>) {
        for state in states.iter().skip(self.measured) {
            for value in &state.values {
                self.count(value);
            }
        }
        self.measured = states.len();
    }

    pub(crate) fn add_steps(&mut self, steps: &EdgeList) {
        self.size += steps.len();
    }

    pub(crate) fn exceeds(&self, limits: StateLimits) -> bool {
        self.measured > limits.states || self.size > limits.size
    }

    fn count(&mut self, value: &Value) {
        self.size += 1;
        match value {
            Value::Set(elements) => {
                if self.is_new(elements) {
                    elements.iter().for_each(|element| self.count(element));
                }
            }
            Value::Fn(entries) => {
                if self.is_new(entries) {
                    for (key, value) in entries.iter() {
                        self.count(key);
                        self.count(value);
                    }
                }
            }
            Value::Record(fields) => {
                if self.is_new(fields) {
                    fields.values().for_each(|value| self.count(value));
                }
            }
            Value::Tuple(elements) => {
                if self.is_new(elements) {
                    elements.iter().for_each(|element| self.count(element));
                }
            }
            Value::Bool(_)
            | Value::Int(_)
            | Value::Str(_)
            | Value::Model(_)
            | Value::IntSet(_)
            | Value::InfiniteSet(_)
            | Value::LazySet(_)
            | Value::LazyFn(_) => {}
        }
    }

    fn is_new<T>(&mut self, shared: &Arc<T>) -> bool {
        self.shared.insert(Arc::as_ptr(shared).cast::<()>().addr())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sequence(length: usize) -> Value {
        Value::tuple(vec![Value::Bool(true); length])
    }

    #[test]
    fn a_shared_value_is_counted_once() {
        let shared = sequence(100);
        let states: IndexSet<State> = (0..10)
            .map(|n| State {
                values: vec![Value::Int(n), shared.clone()],
            })
            .collect();
        let mut held = HeldStates::default();
        held.measure(&states);
        held.measure(&states);
        assert_eq!(held.size, 10 * 2 + 100);
        assert!(held.exceeds(StateLimits {
            states: 9,
            size: 1_000
        }));
        assert!(held.exceeds(StateLimits {
            states: 10,
            size: 119
        }));
        assert!(!held.exceeds(StateLimits {
            states: 10,
            size: 120
        }));
    }
}
