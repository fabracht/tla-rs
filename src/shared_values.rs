//! The states of a run stored with each value of a variable kept once.
//!
//! Most variables of a state have the value they have in many others. A search keeps every
//! state it finds, so equal collections are replaced by one before a state is stored.

use std::hash::{BuildHasherDefault, Hash, Hasher};

use indexmap::IndexMap;
use indexmap::map::RawEntryApiV1;
use indexmap::map::raw_entry_v1::RawEntryMut;

use crate::ast::{State, Value};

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
            let mut last = [0; 8];
            last[..rest.len()].copy_from_slice(rest);
            self.add(u64::from_le_bytes(last));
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

fn hash_of(value: &Value) -> u64 {
    let mut hasher = ValueHasher::default();
    value.hash(&mut hasher);
    hasher.finish()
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

    pub(crate) fn contains(&self, state: &State) -> bool {
        let (hash, _) = Self::hashes(state);
        let found = self
            .states
            .raw_entry_v1()
            .from_hash(hash, |known| known == state);
        found.is_some()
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
