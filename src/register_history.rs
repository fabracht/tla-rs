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
    /// What changed in a sequence, from its start to its end.
    Edits(Vec<Edit>),
}

/// What changed at the place `at` of a sequence, counted after the changes before it.
#[derive(Debug)]
struct Edit {
    at: usize,
    replaced: Replaced,
}

#[derive(Debug)]
enum Replaced {
    Element(Change),
    Part {
        before: Vec<Value>,
        after: Vec<Value>,
    },
}

/// How many places where two sequences differ are aligned. After those, the rest is taken
/// element by element, or as a whole.
const ALIGNED_EDITS: usize = 16;

/// The longest part that is looked for among the elements added or removed at a place, other
/// than one that ends where an equal element is.
const SHORT_PART: usize = 32;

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
        (Value::Tuple(before), Value::Tuple(after)) => Change::Edits(edits(before, after)),
        _ => Change::Whole(before.clone(), after.clone()),
    }
}

/// How many elements at the start of `before` and of `after` are equal.
fn alike(before: &[Value], after: &[Value]) -> usize {
    let pairs = before.iter().zip(after);
    pairs.take_while(|(before, after)| before == after).count()
}

/// What of `before` and of `after`, which start with different elements, to take as replaced:
/// how many elements of each, so that the most of what follows is equal.
fn replaced_part(before: &[Value], after: &[Value]) -> (usize, usize) {
    let (Some(removed), Some(added)) = (before.first(), after.first()) else {
        return (before.len(), after.len());
    };
    let place = |value: &Value, sequence: &[Value]| sequence.iter().position(|it| it == value);
    let backwards = before.iter().rev().zip(after.iter().rev());
    let at_end = backwards
        .take_while(|(before, after)| before == after)
        .count();
    let candidates = (1..=SHORT_PART)
        .flat_map(|count| [(count, 0), (0, count)])
        .chain(place(added, before).map(|count| (count, 0)))
        .chain(place(removed, after).map(|count| (0, count)))
        .chain([(1, 1), (before.len() - at_end, after.len() - at_end)])
        .filter(|(from, to)| *from < before.len() && *to < after.len());
    candidates
        .map(|(from, to)| (alike(&before[from..], &after[to..]), (from, to)))
        .filter(|(common, _)| *common > 0)
        .max_by_key(|(common, (from, to))| (2 * common).saturating_sub(from + to))
        .map_or((1, 1), |(_, part)| part)
}

/// The most pairs of elements of two parts that are all compared by [`cheapest_edits`].
const COMPARED_PAIRS: usize = 1024;

/// Where [`size`] stops counting.
const LARGE: usize = 64;

/// How many values `value` holds, at most [`LARGE`].
fn size(value: &Value) -> usize {
    let mut counted = 1;
    let mut pending = vec![value];
    while let Some(next) = pending.pop() {
        let room = LARGE.saturating_sub(counted);
        let before = pending.len();
        match next {
            Value::Set(members) => pending.extend(members.iter().take(room)),
            Value::Tuple(elements) => pending.extend(elements.iter().take(room)),
            Value::Record(fields) => pending.extend(fields.values().take(room)),
            Value::Fn(points) => pending.extend(points.values().take(room)),
            _ => {}
        }
        counted += pending.len() - before;
        if counted >= LARGE {
            return LARGE;
        }
    }
    counted
}

/// About how many values are kept when `before` becomes `after`: for two collections of one
/// kind as many as one has more than the other, as when it grows.
fn estimated_change(before: &Value, after: &Value) -> usize {
    let grown = match (before, after) {
        _ if before == after => return 0,
        (Value::Set(before), Value::Set(after)) => before.len().abs_diff(after.len()),
        (Value::Tuple(before), Value::Tuple(after)) => before.len().abs_diff(after.len()),
        (Value::Record(before), Value::Record(after)) => before.len().abs_diff(after.len()),
        (Value::Fn(before), Value::Fn(after)) => before.len().abs_diff(after.len()),
        _ => return size(before) + size(after),
    };
    grown.clamp(1, LARGE)
}

/// The edits that make `after`, which starts at `start` in its sequence, of `before` with
/// about the fewest values to keep. Every element of one is compared with every one of the
/// other, but only those that belong together are looked into.
fn cheapest_edits(before: &[Value], after: &[Value], start: usize) -> Vec<Edit> {
    let removed: Vec<usize> = before.iter().map(size).collect();
    let added: Vec<usize> = after.iter().map(size).collect();
    let changed: Vec<Vec<usize>> = (before.iter())
        .map(|old| after.iter().map(|new| estimated_change(old, new)).collect())
        .collect();
    let mut costs = vec![vec![0; after.len() + 1]; before.len() + 1];
    for from in (0..=before.len()).rev() {
        for to in (0..=after.len()).rev() {
            costs[from][to] = match (from < before.len(), to < after.len()) {
                (true, true) => (changed[from][to] + costs[from + 1][to + 1])
                    .min(removed[from] + costs[from + 1][to])
                    .min(added[to] + costs[from][to + 1]),
                (true, false) => removed[from] + costs[from + 1][to],
                (false, true) => added[to] + costs[from][to + 1],
                (false, false) => 0,
            };
        }
    }
    let mut edits = Vec::new();
    let (mut from, mut to) = (0, 0);
    while from < before.len() || to < after.len() {
        let at = start + to;
        let both = from < before.len() && to < after.len();
        if both && costs[from][to] == changed[from][to] + costs[from + 1][to + 1] {
            if changed[from][to] > 0 {
                let replaced = Replaced::Element(change(&before[from], &after[to]));
                edits.push(Edit { at, replaced });
            }
            (from, to) = (from + 1, to + 1);
            continue;
        }
        let is_removed =
            from < before.len() && costs[from][to] == removed[from] + costs[from + 1][to];
        let (old, new) = match is_removed {
            true => (&before[from..=from], &after[to..to]),
            false => (&before[from..from], &after[to..=to]),
        };
        let replaced = Replaced::Part {
            before: old.to_vec(),
            after: new.to_vec(),
        };
        edits.push(Edit { at, replaced });
        (from, to) = (from + old.len(), to + new.len());
    }
    edits
}

/// The edits that make `after` of `before`. A sequence that grows at either end or in the
/// middle, that loses elements at one end and gets others at the other, or some of whose
/// elements change has few and small ones.
fn edits(before: &[Value], after: &[Value]) -> Vec<Edit> {
    let mut edits = Vec::new();
    let (mut from, mut to) = (0, 0);
    loop {
        let common = alike(&before[from..], &after[to..]);
        (from, to) = (from + common, to + common);
        let (old, new) = (&before[from..], &after[to..]);
        let backwards = old.iter().rev().zip(new.iter().rev());
        let at_end = match edits.len() {
            0..ALIGNED_EDITS => backwards.take_while(|(old, new)| old == new).count(),
            _ => 0,
        };
        let (old_part, new_part) = (&old[..old.len() - at_end], &new[..new.len() - at_end]);
        if old_part.len() * new_part.len() <= COMPARED_PAIRS
            && !old_part.is_empty()
            && !new_part.is_empty()
        {
            edits.extend(cheapest_edits(old_part, new_part, to));
            return edits;
        }
        let (removed, added) = match (old.len(), new.len()) {
            (0, 0) => return edits,
            _ if edits.len() < ALIGNED_EDITS => replaced_part(old, new),
            (left, right) if left == right => (1, 1),
            all => all,
        };
        let replaced = match (&old[..removed], &new[..added]) {
            ([before], [after]) => Replaced::Element(change(before, after)),
            (before, after) => Replaced::Part {
                before: before.to_vec(),
                after: after.to_vec(),
            },
        };
        edits.push(Edit { at: to, replaced });
        (from, to) = (from + removed, to + added);
    }
}

fn edit(sequence: &mut Vec<Value>, Edit { at, replaced }: &Edit, direction: Direction) {
    match replaced {
        Replaced::Element(change) => {
            if let Some(element) = sequence.get_mut(*at) {
                let value = std::mem::replace(element, Value::Bool(false));
                *element = applied(value, change, direction);
            }
        }
        Replaced::Part { before, after } => {
            let (old, new) = match direction {
                Direction::Forward => (before, after),
                Direction::Back => (after, before),
            };
            sequence.splice(*at..at + old.len(), new.iter().cloned());
        }
    }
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
        (Value::Tuple(mut elements), Change::Edits(edits)) => {
            let all: &mut Vec<Value> = Arc::make_mut(&mut elements);
            match direction {
                Direction::Forward => edits.iter().for_each(|it| edit(all, it, direction)),
                Direction::Back => edits.iter().rev().for_each(|it| edit(all, it, direction)),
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
        Change::Edits(edits) => {
            for Edit { replaced, .. } in edits {
                match replaced {
                    Replaced::Element(change) => collect_change(change, values),
                    Replaced::Part { before, after } => {
                        values.extend(before.iter().chain(after).cloned());
                    }
                }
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

    /// Any sequence is made of any other, in both directions.
    #[test]
    fn edits_lead_from_a_sequence_to_another() {
        let mut random = fastrand::Rng::with_seed(7);
        for round in 0..20_000 {
            let mut sequence = |longest: usize| {
                let length = random.usize(..=longest);
                let kinds = 1 + round % 4;
                let element = |random: &mut fastrand::Rng| {
                    let number = Value::Int(random.i64(0..=kinds));
                    match random.bool() {
                        true => number,
                        false => Value::tuple(vec![number, Value::Int(0)]),
                    }
                };
                Value::tuple((0..length).map(|_| element(&mut random)).collect())
            };
            let longest = if round % 10 == 0 { 60 } else { 8 };
            let (before, after) = (sequence(longest), sequence(longest));
            let change = change(&before, &after);
            assert_eq!(applied(before.clone(), &change, Direction::Forward), after);
            assert_eq!(applied(after, &change, Direction::Back), before);
        }
    }

    /// Values whose innermost elements all change are compared once at each level.
    #[test]
    fn a_nested_sequence_is_compared_level_by_level() {
        fn nested(depth: usize, innermost: i64) -> Value {
            match depth {
                0 => Value::Int(innermost),
                _ => Value::tuple(vec![nested(depth - 1, innermost); 3]),
            }
        }
        let (before, after) = (nested(9, 0), nested(9, 1));
        let change = change(&before, &after);
        assert_eq!(applied(before, &change, Direction::Forward), after);
    }

    /// A register that collects a value in every state keeps each value once, also deep in it.
    #[test]
    fn a_collection_is_not_kept_for_each_state() {
        let mut history = RegisterHistory::default();
        for count in 0..200 {
            let members = Value::set(numbers(count).into_iter().collect());
            let nested = Value::func([(Value::Int(0), members.clone())].into());
            let window = (count..count + 100).map(Value::Int).collect();
            let bits = (count..count + 100).map(|number| Value::Int(number * number % 7 % 2));
            let mut log = numbers(count);
            log.insert(0, members.clone());
            let previous = Value::set(numbers(count - 1).into_iter().collect());
            let last_two = vec![members.clone(), previous];
            let mut after_header = numbers(count).into_iter().rev().collect::<Vec<_>>();
            after_header.insert(0, members.clone());
            let last_ten = (0..10)
                .map(|back| Value::set(numbers(count - back).into_iter().collect()))
                .collect();
            let mut middle = numbers(count / 2);
            middle.extend((count / 2..count).rev().map(Value::Int));
            history.note(
                usize::try_from(count).unwrap(),
                registers(&[
                    (1, members.clone()),
                    (2, nested),
                    (3, Value::tuple(numbers(count))),
                    (4, Value::tuple((0..count).rev().map(Value::Int).collect())),
                    (5, Value::tuple(window)),
                    (6, Value::tuple(vec![members, Value::Int(count)])),
                    (7, Value::tuple(log)),
                    (8, Value::tuple(bits.collect())),
                    (9, Value::tuple(middle)),
                    (10, Value::tuple(last_two)),
                    (11, Value::tuple(after_header)),
                    (12, Value::tuple(last_ten)),
                ]),
            );
        }
        assert!(history.values().len() < 14_000);
    }
}
