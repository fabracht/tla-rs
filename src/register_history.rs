//! The `TLCSet` registers as each state left them in the search, kept as what changed from
//! one state to the next, so that a register that collects a value in every state does not
//! hold a copy of its collection for each.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::ast::{State, Value};
use crate::symmetry::{Permutation, SymmetryConfig};

/// What changed in one value.
#[derive(Debug)]
enum Change {
    Whole(Value, Value),
    Members {
        added: Vec<Value>,
        removed: Vec<Value>,
    },
    Points(Points<Value>),
    Fields(Points<Arc<str>>),
    Elements(Vec<(usize, Change)>),
    /// What was replaced in a sequence, at its start and then at its end.
    Ends([Splice; 2]),
}

/// The elements `before` that `after` replaced at a place in a sequence.
#[derive(Debug)]
struct Splice {
    at: usize,
    before: Vec<Value>,
    after: Vec<Value>,
}

/// What changed in a map.
type Points<K> = Vec<(K, PointChange)>;

#[derive(Debug)]
enum PointChange {
    Added(Value),
    Removed(Value),
    Changed(Change),
}

#[derive(Clone, Copy, PartialEq)]
enum Direction {
    Forward,
    Back,
}

fn change(before: &Value, after: &Value) -> Change {
    match (before, after) {
        (Value::Set(before), Value::Set(after)) => Change::Members {
            added: after.difference(before).cloned().collect(),
            removed: before.difference(after).cloned().collect(),
        },
        (Value::Fn(before), Value::Fn(after)) => Change::Points(changes(before, after)),
        (Value::Record(before), Value::Record(after)) => Change::Fields(changes(before, after)),
        (Value::Tuple(before), Value::Tuple(after)) => change_of_sequence(before, after),
        _ => Change::Whole(before.clone(), after.clone()),
    }
}

/// The change of a sequence with the least to keep: the elements that differ, or what is
/// before and after a part that the two have in common, as one that grows at either end or
/// that loses elements at one end and gets others at the other has.
fn change_of_sequence(before: &[Value], after: &[Value]) -> Change {
    let place = |value: Option<&Value>, sequence: &[Value]| {
        value.and_then(|value| sequence.iter().position(|other| other == value))
    };
    let alike_from = |(from, to): (usize, usize)| {
        let pairs = before[from..].iter().zip(&after[to..]);
        pairs.take_while(|(before, after)| before == after).count()
    };
    let backwards = before.iter().rev().zip(after.iter().rev());
    let at_end = backwards
        .take_while(|(before, after)| before == after)
        .count();
    let starts = [
        Some((0, 0)),
        Some((before.len() - at_end, after.len() - at_end)),
        place(after.first(), before).map(|from| (from, 0)),
        place(before.first(), after).map(|to| (0, to)),
    ];
    let (common, (from, to)) = starts
        .into_iter()
        .flatten()
        .map(|start| (alike_from(start), start))
        .max()
        .unwrap_or_default();
    let replaced = before.len() + after.len() - 2 * common;
    let pairs = || before.iter().zip(after).enumerate();
    let differing = pairs().filter(|(_, (before, after))| before != after);
    if before.len() == after.len() && differing.clone().count() <= replaced {
        return Change::Elements(
            differing
                .map(|(index, (before, after))| (index, change(before, after)))
                .collect(),
        );
    }
    let start = Splice {
        at: 0,
        before: before[..from].to_vec(),
        after: after[..to].to_vec(),
    };
    let end = Splice {
        at: to + common,
        before: before[from + common..].to_vec(),
        after: after[to + common..].to_vec(),
    };
    Change::Ends([start, end])
}

fn changes<K: Ord + Clone>(before: &BTreeMap<K, Value>, after: &BTreeMap<K, Value>) -> Points<K> {
    let removed = (before.iter())
        .filter(|(key, _)| !after.contains_key(*key))
        .map(|(key, value)| (key.clone(), PointChange::Removed(value.clone())));
    let others = after.iter().filter_map(|(key, value)| {
        let change = match before.get(key) {
            None => PointChange::Added(value.clone()),
            Some(before) if before == value => return None,
            Some(before) => PointChange::Changed(change(before, value)),
        };
        Some((key.clone(), change))
    });
    removed.chain(others).collect()
}

fn applied(value: Value, change: &Change, direction: Direction) -> Value {
    let forward = direction == Direction::Forward;
    match (value, change) {
        (Value::Set(mut members), Change::Members { added, removed }) => {
            let (added, removed) = match forward {
                true => (added, removed),
                false => (removed, added),
            };
            let all: &mut BTreeSet<Value> = Arc::make_mut(&mut members);
            for member in removed {
                all.remove(member);
            }
            all.extend(added.iter().cloned());
            Value::Set(members)
        }
        (Value::Fn(mut points), Change::Points(changes)) => {
            apply(Arc::make_mut(&mut points), changes, direction);
            Value::Fn(points)
        }
        (Value::Record(mut fields), Change::Fields(changes)) => {
            apply(Arc::make_mut(&mut fields), changes, direction);
            Value::Record(fields)
        }
        (Value::Tuple(mut elements), Change::Elements(changes)) => {
            let all: &mut Vec<Value> = Arc::make_mut(&mut elements);
            for (index, change) in changes {
                if let Some(element) = all.get_mut(*index) {
                    let value = std::mem::replace(element, Value::Bool(false));
                    *element = applied(value, change, direction);
                }
            }
            Value::Tuple(elements)
        }
        (Value::Tuple(mut elements), Change::Ends([start, end])) => {
            let all: &mut Vec<Value> = Arc::make_mut(&mut elements);
            let splices = match forward {
                true => [start, end],
                false => [end, start],
            };
            for Splice { at, before, after } in splices {
                let (old, new) = match forward {
                    true => (before, after),
                    false => (after, before),
                };
                all.splice(*at..at + old.len(), new.iter().cloned());
            }
            Value::Tuple(elements)
        }
        (_, Change::Whole(before, after)) => if forward { after } else { before }.clone(),
        (value, _) => value,
    }
}

fn apply<K: Ord + Clone>(
    map: &mut BTreeMap<K, Value>,
    changes: &[(K, PointChange)],
    direction: Direction,
) {
    let forward = direction == Direction::Forward;
    for (key, change) in changes {
        match change {
            PointChange::Added(value) if forward => {
                map.insert(key.clone(), value.clone());
            }
            PointChange::Removed(value) if !forward => {
                map.insert(key.clone(), value.clone());
            }
            PointChange::Added(_) | PointChange::Removed(_) => {
                map.remove(key);
            }
            PointChange::Changed(change) => {
                if let Some(value) = map.remove(key) {
                    map.insert(key.clone(), applied(value, change, direction));
                }
            }
        }
    }
}

/// The registers each state of a search left, in the order of the states.
#[derive(Default)]
pub struct RegisterHistory {
    /// What each state changed since the one before it, and the first since no register was set.
    changes: Vec<Points<Value>>,
    last: BTreeMap<Value, Value>,
}

impl RegisterHistory {
    /// Notes that the state `index` left `registers`. A state before it that was not noted has
    /// them too.
    pub(crate) fn note(&mut self, index: usize, registers: BTreeMap<Value, Value>) {
        if index < self.changes.len() {
            return;
        }
        self.changes.push(changes(&self.last, &registers));
        self.changes.resize_with(index + 1, Vec::new);
        self.last = registers;
    }

    /// The values in the changes, each as a state, which hold every element that a register
    /// held at some time.
    pub(crate) fn values(&self) -> Vec<State> {
        let mut values = Vec::new();
        for changes in &self.changes {
            collect(changes, &mut values, Value::clone);
        }
        values
            .into_iter()
            .map(|value| State {
                values: vec![value],
            })
            .collect()
    }
}

fn collect<K>(changes: &Points<K>, values: &mut Vec<Value>, key_value: impl Fn(&K) -> Value) {
    for (key, change) in changes {
        values.push(key_value(key));
        match change {
            PointChange::Added(value) | PointChange::Removed(value) => values.push(value.clone()),
            PointChange::Changed(change) => collect_change(change, values),
        }
    }
}

fn collect_change(change: &Change, values: &mut Vec<Value>) {
    match change {
        Change::Whole(before, after) => values.extend([before.clone(), after.clone()]),
        Change::Members { added, removed } => values.extend(added.iter().chain(removed).cloned()),
        Change::Points(changes) => collect(changes, values, Value::clone),
        Change::Fields(changes) => collect(changes, values, |field| Value::Str(field.clone())),
        Change::Elements(changes) => {
            for (_, change) in changes {
                collect_change(change, values);
            }
        }
        Change::Ends(splices) => {
            for Splice { before, after, .. } in splices {
                values.extend(before.iter().chain(after).cloned());
            }
        }
    }
}

/// Where the states of a graph that `SYMMETRY` is taken out of come from: the state of the
/// search, and which of the renamings makes one of it.
#[derive(Default)]
pub struct RenamedStates {
    pub(crate) renamings: Vec<Permutation>,
    pub(crate) origins: Vec<(usize, usize)>,
}

/// The registers of the states of a graph, whose states are those of the search or
/// [`RenamedStates`] of them.
#[derive(Clone, Copy)]
pub struct StateRegisters<'a> {
    pub history: &'a RegisterHistory,
    pub renamed: Option<&'a RenamedStates>,
}

/// Goes from the registers of one state to those of another.
pub(crate) struct RegisterCursor<'a> {
    registers: StateRegisters<'a>,
    /// How many changes `current` has.
    applied: usize,
    current: BTreeMap<Value, Value>,
}

impl<'a> RegisterCursor<'a> {
    pub(crate) fn new(registers: StateRegisters<'a>) -> Self {
        Self {
            registers,
            applied: 0,
            current: BTreeMap::new(),
        }
    }

    /// Gives `TLCGet` the registers of the state `index` of the graph.
    pub(crate) fn set_for(&mut self, index: usize) {
        let StateRegisters { history, renamed } = self.registers;
        let (origin, renaming) = match renamed.and_then(|renamed| {
            let (origin, renaming) = *renamed.origins.get(index)?;
            Some((origin, renamed.renamings.get(renaming)?))
        }) {
            Some((origin, renaming)) => (origin, Some(renaming)),
            None => (index, None),
        };
        let wanted = (origin + 1).min(history.changes.len());
        if wanted != self.applied {
            crate::eval::set_registers(BTreeMap::new());
        }
        while self.applied < wanted {
            let changes = &history.changes[self.applied];
            apply(&mut self.current, changes, Direction::Forward);
            self.applied += 1;
        }
        while self.applied > wanted {
            self.applied -= 1;
            let changes = &history.changes[self.applied];
            apply(&mut self.current, changes, Direction::Back);
        }
        crate::eval::set_registers(match renaming {
            Some(renaming) => renamed_registers(&self.current, renaming),
            None => self.current.clone(),
        });
    }
}

fn renamed_registers(
    registers: &BTreeMap<Value, Value>,
    renaming: &Permutation,
) -> BTreeMap<Value, Value> {
    let (keys, values): (Vec<Value>, Vec<Value>) = registers
        .iter()
        .map(|(key, value)| (key.clone(), value.clone()))
        .unzip();
    let renamed = SymmetryConfig::new().permute(&State { values }, renaming);
    keys.into_iter().zip(renamed.values).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn numbers(count: i64) -> Vec<Value> {
        (0..count).map(Value::Int).collect()
    }

    fn registers(entries: &[(i64, Value)]) -> BTreeMap<Value, Value> {
        (entries.iter())
            .map(|(key, value)| (Value::Int(*key), value.clone()))
            .collect()
    }

    /// Every kind of value, growing, shrinking and replaced, is found again in any order.
    #[test]
    fn registers_are_found_again_in_any_order() {
        let set = |count| Value::set(numbers(count).into_iter().collect());
        let sequence = |count| Value::tuple(numbers(count));
        let window = |first, end| Value::tuple((first..end).map(Value::Int).collect());
        let function = |count| {
            Value::func(
                (0..count)
                    .map(|key| (Value::Int(key + 5), set(key)))
                    .collect(),
            )
        };
        let record =
            |count| Value::record([("f".into(), set(count)), ("g".into(), Value::Int(3))].into());
        let left = [
            registers(&[]),
            registers(&[(1, set(3))]),
            registers(&[(1, set(4)), (2, sequence(2))]),
            registers(&[(1, set(1)), (2, sequence(4)), (3, function(3))]),
            registers(&[(1, Value::Bool(true)), (2, sequence(1)), (3, function(2))]),
            registers(&[(2, record(1)), (3, function(4))]),
            registers(&[(2, record(5)), (3, set(2)), (4, window(0, 5))]),
            registers(&[(4, window(1, 6))]),
            registers(&[(4, window(0, 7))]),
            registers(&[(4, Value::tuple(vec![window(0, 7), set(1)]))]),
            registers(&[(4, Value::tuple(vec![window(3, 9), set(2)]))]),
            registers(&[(4, Value::tuple(vec![set(2), set(2), set(2)]))]),
            registers(&[(4, Value::tuple(vec![set(2), set(3), set(2)]))]),
            registers(&[(4, Value::tuple(vec![]))]),
        ];
        let mut history = RegisterHistory::default();
        for (index, registers) in left.iter().enumerate() {
            history.note(index, registers.clone());
        }
        let mut cursor = RegisterCursor::new(StateRegisters {
            history: &history,
            renamed: None,
        });
        for index in [3, 0, 6, 2, 5, 13, 4, 1, 9, 6, 6, 12, 7, 11, 8, 10, 13, 0] {
            cursor.set_for(index);
            assert_eq!(crate::eval::registers(), left[index], "{index}");
        }
        crate::eval::set_registers(BTreeMap::new());
    }

    /// A register that collects a value in every state keeps each value once, also deep in it.
    #[test]
    fn a_collection_is_not_kept_for_each_state() {
        let mut history = RegisterHistory::default();
        for count in 0..200 {
            let members = Value::set(numbers(count).into_iter().collect());
            let nested = Value::func([(Value::Int(0), members.clone())].into());
            let window = (count..count + 100).map(Value::Int).collect();
            history.note(
                usize::try_from(count).unwrap(),
                registers(&[
                    (1, members.clone()),
                    (2, nested),
                    (3, Value::tuple(numbers(count))),
                    (4, Value::tuple((0..count).rev().map(Value::Int).collect())),
                    (5, Value::tuple(window)),
                    (6, Value::tuple(vec![members, Value::Int(count)])),
                ]),
            );
        }
        assert!(history.values().len() < 5000);
    }
}
