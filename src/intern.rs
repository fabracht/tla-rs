use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::shared_values::HashesValues;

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
