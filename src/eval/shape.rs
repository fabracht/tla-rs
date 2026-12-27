//! What values are built like, read once each to see that any two of them can be compared.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::sync::Arc;

use super::compare::{Kind, atom_kind, kind};
use crate::ast::Value;

/// What the values admitted so far are built like. Values that differ in what TLC compares
/// before any part, the length of tuples or the fields of records, always differ, so each
/// length and each list of fields has a shape of its own. A model value differs from
/// anything else and is part of every shape, unless it has a type.
#[derive(Default)]
pub(crate) enum Shape<'a> {
    /// No value, or model values without a type only.
    #[default]
    Unknown,
    Atom(Kind),
    /// Sets, by what all their members are built like.
    Set(Box<Shape<'a>>),
    /// Functions, by the elements of their domains and by their values.
    Function(Box<(Shape<'a>, Shape<'a>)>),
    /// Tuples, by length.
    Tuples(BTreeMap<usize, Vec<Shape<'a>>>),
    /// Records, by their fields.
    Records(BTreeMap<Fields<'a>, Vec<Shape<'a>>>),
}

/// The names of the fields of a record, in an order that asks for their number first.
pub(crate) struct Fields<'a>(&'a BTreeMap<Arc<str>, Value>);

impl Ord for Fields<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        let compare = |(name, other): (&Arc<str>, &Arc<str>)| match Arc::ptr_eq(name, other) {
            true => Ordering::Equal,
            false => name.cmp(other),
        };
        let names = || self.0.keys().zip(other.0.keys()).map(compare);
        self.0.len().cmp(&other.0.len()).then_with(|| {
            names()
                .find(|order| order.is_ne())
                .unwrap_or(Ordering::Equal)
        })
    }
}

impl PartialOrd for Fields<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for Fields<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for Fields<'_> {}

impl<'a> Shape<'a> {
    /// Whether `value` can be compared with every value that was admitted, seen from what
    /// they are built like. The shape then describes `value` too.
    pub(crate) fn admits(&mut self, value: &'a Value) -> bool {
        match value {
            Value::Model(_) | Value::Bool(_) | Value::Int(_) | Value::Str(_) => {
                self.admits_atom(kind(value))
            }
            Value::Set(members) => {
                self.start(|| Shape::Set(Box::default()));
                let Shape::Set(shape) = self else {
                    return false;
                };
                match atom_kind(members) {
                    Some(atom) => shape.admits_atom(atom),
                    None => members.iter().all(|member| shape.admits(member)),
                }
            }
            Value::Fn(entries) => {
                self.start(|| Shape::Function(Box::default()));
                let Shape::Function(shapes) = self else {
                    return false;
                };
                entries
                    .iter()
                    .all(|(key, value)| shapes.0.admits(key) && shapes.1.admits(value))
            }
            Value::Tuple(parts) => {
                self.start(|| Shape::Tuples(BTreeMap::new()));
                let Shape::Tuples(forms) = self else {
                    return false;
                };
                let form = forms
                    .entry(parts.len())
                    .or_insert_with(|| unknown_parts(parts.len()));
                admit_all(form, parts.iter())
            }
            Value::Record(fields) => {
                self.start(|| Shape::Records(BTreeMap::new()));
                let Shape::Records(forms) = self else {
                    return false;
                };
                let form = forms
                    .entry(Fields(fields))
                    .or_insert_with(|| unknown_parts(fields.len()));
                admit_all(form, fields.values())
            }
            Value::IntSet(_) | Value::InfiniteSet(_) | Value::LazySet(_) | Value::LazyFn(_) => {
                false
            }
        }
    }

    fn admits_atom(&mut self, atom: Kind) -> bool {
        if atom == Kind::Model {
            return true;
        }
        self.start(|| Shape::Atom(atom));
        matches!(self, Shape::Atom(known) if *known == atom)
    }

    fn start(&mut self, shape: impl FnOnce() -> Self) {
        if matches!(self, Shape::Unknown) {
            *self = shape();
        }
    }
}

fn unknown_parts<'a>(count: usize) -> Vec<Shape<'a>> {
    std::iter::repeat_with(Shape::default).take(count).collect()
}

fn admit_all<'a>(shapes: &mut [Shape<'a>], parts: impl Iterator<Item = &'a Value>) -> bool {
    shapes
        .iter_mut()
        .zip(parts)
        .all(|(shape, part)| shape.admits(part))
}
