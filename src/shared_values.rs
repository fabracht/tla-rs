//! The states of a run stored with each value of a variable kept once.
//!
//! Most variables of a state have the value they have in many others. A search keeps every
//! state it finds, so equal collections are replaced by one before a state is stored.

use std::any::Any;
use std::cell::RefCell;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::sync::Weak;

use indexmap::IndexMap;
use indexmap::map::RawEntryApiV1;
use indexmap::map::raw_entry_v1::RawEntryMut;

use crate::ast::{State, Value};
use crate::eval::{collection_address, weak_collection};

const MULTIPLIER: u64 = 0x9E37_79B9_7F4A_7C15;
const OFFSET: u64 = 0xA076_1D64_78BD_642F;

/// Hashes 64 bits at a time: the 128-bit product of what was read before and the new bits,
/// folded. The states of a search are hashed several times each, and nothing chooses them to
/// collide, which is what the standard hasher guards against at several times the cost.
#[derive(Default, Clone, Copy)]
pub(crate) struct ValueHasher(u64);

impl ValueHasher {
    fn add(&mut self, bits: u64) {
        let product = u128::from(self.0 ^ bits ^ OFFSET) * u128::from(MULTIPLIER);
        self.0 = (product as u64) ^ ((product >> 64) as u64).rotate_left(32);
    }
}

impl Hasher for ValueHasher {
    fn finish(&self) -> u64 {
        let mut last = *self;
        last.add(0);
        last.0
    }

    fn write(&mut self, bytes: &[u8]) {
        let (chunks, rest) = bytes.as_chunks::<8>();
        for chunk in chunks {
            self.add(u64::from_le_bytes(*chunk));
        }
        if !rest.is_empty() {
            let last = rest
                .iter()
                .fold(0, |last, &byte| last << 8 | u64::from(byte));
            self.add(last);
        }
    }

    fn write_u8(&mut self, value: u8) {
        self.add(u64::from(value));
    }

    fn write_u32(&mut self, value: u32) {
        self.add(u64::from(value));
    }

    fn write_u64(&mut self, value: u64) {
        self.add(value);
    }

    fn write_usize(&mut self, value: usize) {
        self.add(value as u64);
    }
}

pub(crate) type HashesValues = BuildHasherDefault<ValueHasher>;

/// The hash of a collection, with a reference that does not keep its members.
type RememberedHash = (Weak<dyn Any>, u64);

/// How many hashes are remembered, a power of two.
const REMEMBERED_HASHES: usize = 1 << 10;

thread_local! {
    /// The hashes of the collections hashed last, each with a reference to the collection that
    /// keeps its address from another one but not its members: a successor has most of the
    /// values of the state it comes from, and is hashed among the successors, when it is stored
    /// and for its invariants.
    static HASHES: RefCell<Vec<Option<RememberedHash>>> = const { RefCell::new(Vec::new()) };
}

/// Drops the collections whose hashes are remembered.
pub(crate) fn forget_hashes() {
    HASHES.with_borrow_mut(Vec::clear);
}

/// The hash of `value`, equal for equal values.
pub(crate) fn hash_of(value: &Value) -> u64 {
    let compute = || {
        let mut hasher = ValueHasher::default();
        value.hash(&mut hasher);
        hasher.finish()
    };
    let Some((address, collection)) = collection_address(value).zip(weak_collection(value)) else {
        return compute();
    };
    HASHES.with_borrow_mut(|hashes| {
        if hashes.is_empty() {
            hashes.resize(REMEMBERED_HASHES, None);
        }
        let place = (address >> 4 ^ address >> 14) & (REMEMBERED_HASHES - 1);
        match &hashes[place] {
            Some((known, hash)) if known.as_ptr().cast::<()>() as usize == address => *hash,
            _ => {
                let hash = compute();
                hashes[place] = Some((collection, hash));
                hash
            }
        }
    })
}

/// Distinct states in the order they were added.
#[derive(Default)]
pub(crate) struct StoredStates {
    states: IndexMap<State, (), HashesValues>,
    values: IndexMap<Value, (), HashesValues>,
}

impl StoredStates {
    pub(crate) fn len(&self) -> usize {
        self.states.len()
    }

    pub(crate) fn get(&self, index: usize) -> Option<&State> {
        self.states.get_index(index).map(|(state, ())| state)
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &State> {
        self.states.keys()
    }

    /// The index of `state`, if it was added.
    pub(crate) fn position(&self, state: &State) -> Option<usize> {
        let (hash, _) = Self::hashes(state);
        (self.states.raw_entry_v1()).index_from_hash(hash, |known| known == state)
    }

    /// Adds `state`: its index and whether it is new.
    pub(crate) fn insert(&mut self, mut state: State) -> (usize, bool) {
        let (hash, value_hashes) = Self::hashes(&state);
        match self
            .states
            .raw_entry_mut_v1()
            .from_hash(hash, |known| *known == state)
        {
            RawEntryMut::Occupied(known) => (known.index(), false),
            RawEntryMut::Vacant(place) => {
                let index = place.index();
                for (value, hash) in state.values.iter_mut().zip(value_hashes) {
                    share(&mut self.values, value, hash);
                }
                place.insert_hashed_nocheck(hash, state, ());
                (index, true)
            }
        }
    }

    /// The hash of `state` and those of its values, from which it is made.
    fn hashes(state: &State) -> (u64, Vec<u64>) {
        let values: Vec<u64> = state.values.iter().map(hash_of).collect();
        let mut hasher = ValueHasher::default();
        for hash in &values {
            hasher.write_u64(*hash);
        }
        (hasher.finish(), values)
    }
}

/// Replaces `value`, whose hash is `hash`, by the equal one among `values`, or adds it there. A
/// scalar takes no memory of its own, and a value held by its parts is left as it is.
fn share(values: &mut IndexMap<Value, (), HashesValues>, value: &mut Value, hash: u64) {
    if !matches!(
        value,
        Value::Set(_) | Value::Fn(_) | Value::Record(_) | Value::Tuple(_)
    ) {
        return;
    }
    let is_equal = |known: &Value| crate::lazy_value::without_noting(|| known == value);
    match values.raw_entry_mut_v1().from_hash(hash, is_equal) {
        RawEntryMut::Occupied(known) => *value = known.key().clone(),
        RawEntryMut::Vacant(place) => {
            place.insert_hashed_nocheck(hash, value.clone(), ());
        }
    }
}

/// The hash of a list of values.
pub(crate) fn combined_hash(values: &[&Value]) -> u64 {
    values.iter().fold(0, |hash, value| {
        (hash.rotate_left(5) ^ hash_of(value)).wrapping_mul(MULTIPLIER)
    })
}

/// A value for each of some lists of values, which are looked up by their [`combined_hash`].
#[derive(Default)]
pub(crate) struct KnownValues(IndexMap<Vec<Value>, Value, HashesValues>);

impl KnownValues {
    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    /// The value for `values`, whose hash is `hash`. Values held by their parts that cannot be
    /// compared count as different.
    pub(crate) fn get(&self, hash: u64, values: &[&Value]) -> Option<&Value> {
        let is_equal = |known: &Vec<Value>| {
            crate::lazy_value::without_noting(|| known.iter().eq(values.iter().copied()))
        };
        let found = self.0.raw_entry_v1().from_hash(hash, is_equal);
        found.map(|(_, value)| value)
    }

    /// Adds `value` for `values`, which have none, with the hash `hash`.
    pub(crate) fn insert(&mut self, hash: u64, values: Vec<Value>, value: Value) {
        if let RawEntryMut::Vacant(place) = self.0.raw_entry_mut_v1().from_hash(hash, |_| false) {
            place.insert_hashed_nocheck(hash, values, value);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{KnownValues, StoredStates, hash_of};
    use crate::ast::{State, Value};
    use crate::eval::is_known_same;

    fn pair(left: i64, right: i64) -> Value {
        Value::tuple(vec![Value::Int(left), Value::Int(right)])
    }

    fn state(values: &[Value]) -> State {
        State {
            values: values.to_vec(),
        }
    }

    #[test]
    fn states_are_told_apart_and_keep_their_order() {
        let mut states = StoredStates::default();
        let (first, second) = (
            state(&[pair(1, 2), Value::Int(0)]),
            state(&[pair(1, 2), Value::Int(1)]),
        );
        assert_eq!(states.insert(first.clone()), (0, true));
        assert_eq!(states.insert(second.clone()), (1, true));
        assert_eq!(
            states.insert(state(&[pair(1, 2), Value::Int(0)])),
            (0, false)
        );
        assert_eq!(states.position(&second), Some(1));
        assert_eq!(states.position(&state(&[pair(2, 1), Value::Int(0)])), None);
        assert_eq!(states.iter().collect::<Vec<_>>(), [&first, &second]);
    }

    #[test]
    fn equal_values_of_stored_states_are_one() {
        let mut states = StoredStates::default();
        for count in 0..2 {
            states.insert(state(&[pair(1, 2), Value::Int(count)]));
        }
        let values: Vec<&Value> = states.iter().map(|state| &state.values[0]).collect();
        assert!(is_known_same(values[0], values[1]));
    }

    #[test]
    fn a_remembered_hash_is_that_of_the_value() {
        for number in 0..5000 {
            let hash = hash_of(&pair(number, number));
            assert_eq!(hash_of(&pair(number, number)), hash);
        }
    }

    #[test]
    fn a_remembered_hash_does_not_keep_the_value() {
        let members = std::sync::Arc::new(vec![Value::Int(1)]);
        let collection = std::sync::Arc::downgrade(&members);
        hash_of(&Value::Tuple(members));
        assert!(collection.upgrade().is_none());
    }

    #[test]
    fn known_values_with_one_hash_are_compared() {
        let mut known = KnownValues::default();
        known.insert(7, vec![pair(1, 2)], Value::Bool(true));
        let found = |value: Value| known.get(7, &[&value]).cloned();
        assert_eq!(found(pair(1, 2)), Some(Value::Bool(true)));
        assert_eq!(found(pair(2, 1)), None);
    }
}
