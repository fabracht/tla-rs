//! What values are built like, read once each to see that any two of them can be compared.

use std::collections::BTreeMap;
use std::sync::Arc;

use super::compare::{Kind, atom_kind, kind};
use crate::ast::Value;

/// What the values admitted so far are built like. Values that differ in what TLC compares
/// before any part, the length of tuples or the fields of records, always differ, so each
/// length and each list of fields has a shape of its own. A model value differs from
/// anything else and is part of every shape.
#[derive(Default)]
pub(crate) enum Shape<'a> {
    /// No value, or model values only.
    #[default]
    Unknown,
    Atom(Kind),
    /// Sets, by what all their members are built like.
    Set(Box<Shape<'a>>),
    /// Functions, by the elements of their domains and by their values.
    Function(Box<(Shape<'a>, Shape<'a>)>),
    /// Tuples, by length.
    Tuples(BTreeMap<usize, Vec<Shape<'a>>>),
    Records(Vec<RecordShape<'a>>),
}

/// What the records with the fields of `named` are built like, field by field.
pub(crate) struct RecordShape<'a> {
    named: &'a BTreeMap<Arc<str>, Value>,
    fields: Vec<Shape<'a>>,
}

impl<'a> Shape<'a> {
    /// Whether `value` can be compared with every value that was admitted, seen from what
    /// they are built like. The shape then describes `value` too.
    pub(crate) fn admits(&mut self, value: &'a Value) -> bool {
        match value {
            Value::Model(_) => true,
            Value::Bool(_) | Value::Int(_) | Value::Str(_) => self.admits_atom(kind(value)),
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
                self.start(|| Shape::Records(Vec::new()));
                let Shape::Records(forms) = self else {
                    return false;
                };
                let known = forms.iter().position(|form| {
                    form.named.len() == fields.len() && form.named.keys().eq(fields.keys())
                });
                let form = known.unwrap_or_else(|| {
                    forms.push(RecordShape {
                        named: fields.as_ref(),
                        fields: unknown_parts(fields.len()),
                    });
                    forms.len() - 1
                });
                admit_all(&mut forms[form].fields, fields.values())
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
