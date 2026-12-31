use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::shared_values::{HashesValues, MULTIPLIER};

thread_local! {
    static NAMES: RefCell<HashSet<Arc<str>>> = RefCell::new(HashSet::new());
    static PRIMED: RefCell<HashMap<Box<str>, Arc<str>, HashesValues>> = RefCell::default();
}

pub fn intern(s: &str) -> Arc<str> {
    NAMES.with(|m| {
        if let Some(existing) = m.borrow().get(s) {
            return existing.clone();
        }
        let interned: Arc<str> = Arc::from(s);
        m.borrow_mut().insert(interned.clone());
        interned
    })
}

pub fn primed_name(base: &str) -> Arc<str> {
    PRIMED.with(|m| {
        if let Some(existing) = m.borrow().get(base) {
            return existing.clone();
        }
        let interned: Arc<str> = Arc::from(format!("{}'", base));
        m.borrow_mut().insert(Box::from(base), interned.clone());
        interned
    })
}

/// A number that equal names have alike and that few others share, made of the length of the name
/// and its first and last eight bytes: names often differ at one end only, as `n1_vote` and
/// `n2_vote` or `v1` and `v2` do.
pub(crate) fn signature(name: &str) -> u64 {
    let bytes = name.as_bytes();
    let (first, last) = match (bytes.first_chunk::<8>(), bytes.last_chunk::<8>()) {
        (Some(first), Some(last)) => (u64::from_be_bytes(*first), u64::from_be_bytes(*last)),
        _ => (
            0,
            bytes
                .iter()
                .fold(0, |number, &byte| number << 8 | u64::from(byte)),
        ),
    };
    first.wrapping_mul(MULTIPLIER) ^ last ^ (bytes.len() as u64) << 56
}

/// The position of the last of `items` whose name is `key`. The names of a specification are
/// interned, so the texts are compared only when no item has the very name.
pub(crate) fn last_position<T>(
    items: &[T],
    name: impl Fn(&T) -> &Arc<str>,
    key: &Arc<str>,
) -> Option<usize> {
    let first_byte = key.as_bytes().first();
    items
        .iter()
        .rposition(|item| Arc::ptr_eq(name(item), key))
        .or_else(|| {
            items.iter().rposition(|item| {
                let name = name(item);
                name.len() == key.len() && name.as_bytes().first() == first_byte && name == key
            })
        })
}

pub fn clear() {
    NAMES.with(|m| m.borrow_mut().clear());
    PRIMED.with(|m| m.borrow_mut().clear());
}

#[cfg(test)]
mod tests {
    use super::signature;

    #[test]
    fn a_signature_tells_length_and_both_ends() {
        let texts = [
            "",
            "x",
            "x'",
            "v1",
            "v2",
            "v1'",
            "1234567",
            "12345678",
            "a2345678'",
            "n01_counter'",
            "n02_counter'",
            "n01_counted'",
        ];
        let mut signatures = texts.map(signature).to_vec();
        signatures.sort_unstable();
        signatures.dedup();
        assert_eq!(signatures.len(), texts.len());
        assert_eq!(
            signature("12345678a12345678"),
            signature("12345678b12345678")
        );
        assert_ne!(
            signature("12345678a12345678"),
            signature("12345678aa12345678")
        );
    }
}
