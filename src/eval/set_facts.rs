//! Facts about all the members of an enumerated set, kept while the set is in memory.
//!
//! Whether a value can be compared with every member of a set, and whether every
//! member is a tuple of some shape, are questions about the whole set: answering
//! from the members met first would make an error depend on their order. A spec
//! asks them again and again of the same set, or of that set with a few members
//! more, so the answer is found once for a set and carried over to its unions.
//!
//! A set is known by its address. The `Weak` pointer kept with the facts holds that
//! address after the set is dropped, so no other set can take it, and a set that is
//! pointed to is never changed in place.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::{Arc, Weak};

use crate::ast::{TuplePattern, Value};

type Members = BTreeSet<Value>;

/// The facts about a set with at most this many members are not kept.
pub(crate) const FEW_MEMBERS: usize = 4;

/// How many sets the facts are kept of. A set takes the place of the one before it
/// with the same `slot`.
const KEPT_SETS: usize = 16_384;

/// The most forms of tuples or records one shape tells apart.
const FORMS: usize = 64;

/// Whether tuples or records that differ in the string at some position or field are
/// told apart by it, as the messages of a protocol are by their `type`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Tags {
    Ignored,
    Read,
}

/// Values every two of which `=` can compare, or a model value, which it compares
/// with anything: two that differ do so in a part both have, or in their domains,
/// and the parts there are of one `Shape` again.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Shape {
    /// Nothing but model values so far.
    Any,
    Bool,
    Int,
    Str,
    Set(Box<Shape>),
    /// Functions, with the shapes of the elements of their domains and of their values.
    Function(Box<Shape>, Box<Shape>),
    Tuple(Vec<Form>),
    Record(Vec<Form>),
}

/// Tuples of one length, or records with the same fields.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Form {
    /// The fields, none for a tuple.
    fields: Vec<Arc<str>>,
    /// The string all of them hold at a position, where tags are read and it is one.
    tags: Vec<Option<Arc<str>>>,
    /// The shape of the values at each position.
    parts: Vec<Shape>,
}

/// A tuple or a record.
#[derive(Clone, Copy)]
enum Parts<'a> {
    Elements(&'a [Value]),
    Fields(&'a BTreeMap<Arc<str>, Value>),
}

impl<'a> Parts<'a> {
    fn len(self) -> usize {
        match self {
            Parts::Elements(elements) => elements.len(),
            Parts::Fields(fields) => fields.len(),
        }
    }

    fn fields(self) -> Vec<Arc<str>> {
        match self {
            Parts::Elements(_) => Vec::new(),
            Parts::Fields(fields) => fields.keys().cloned().collect(),
        }
    }

    /// Whether `test` holds for each value and its position.
    fn all(self, mut test: impl FnMut(usize, &'a Value) -> bool) -> bool {
        match self {
            Parts::Elements(elements) => elements
                .iter()
                .enumerate()
                .all(|(position, value)| test(position, value)),
            Parts::Fields(fields) => fields
                .values()
                .enumerate()
                .all(|(position, value)| test(position, value)),
        }
    }
}

fn tag(value: &Value, tags: Tags) -> Option<&Arc<str>> {
    match (tags, value) {
        (Tags::Read, Value::Str(text)) => Some(text),
        _ => None,
    }
}

impl Form {
    fn of(value: Parts, tags: Tags) -> Form {
        let mut own = Vec::with_capacity(value.len());
        value.all(|_, part| {
            own.push(tag(part, tags).cloned());
            true
        });
        Form {
            fields: value.fields(),
            tags: own,
            parts: vec![Shape::Any; value.len()],
        }
    }

    fn has_domain_of(&self, value: Parts) -> bool {
        self.parts.len() == value.len()
            && match value {
                Parts::Elements(_) => true,
                Parts::Fields(fields) => self.fields.iter().eq(fields.keys()),
            }
    }

    fn is_tagged_as(&self, value: Parts, tags: Tags) -> bool {
        tags == Tags::Ignored
            || value.all(|position, part| self.tags[position].as_ref() == tag(part, tags))
    }

    /// Whether every value of this form differs from the tuple or record in a string.
    fn differs_in_a_tag(&self, value: Parts) -> bool {
        !value.all(|position, part| match (&self.tags[position], part) {
            (Some(own), Value::Str(text)) => own == text,
            _ => true,
        })
    }

    /// Whether the tuple or record can be compared with every one of this form.
    fn accepts(&self, value: Parts) -> bool {
        !self.has_domain_of(value)
            || self.differs_in_a_tag(value)
            || value.all(|position, part| self.parts[position].accepts(part))
    }

    fn admits(&mut self, value: Parts, tags: Tags) -> bool {
        value.all(|position, part| self.parts[position].admits(part, tags))
    }
}

/// Whether the tuple or record can be compared with every one of `forms`, which then
/// have its form.
fn forms_admit(forms: &mut Vec<Form>, value: Parts, tags: Tags) -> bool {
    let own = forms
        .iter_mut()
        .find(|form| form.has_domain_of(value) && form.is_tagged_as(value, tags));
    if let Some(form) = own {
        return form.admits(value, tags);
    }
    let told_apart = forms
        .iter()
        .all(|form| !form.has_domain_of(value) || form.differs_in_a_tag(value));
    if !told_apart || forms.len() == FORMS {
        return false;
    }
    let mut form = Form::of(value, tags);
    let admitted = form.admits(value, tags);
    forms.push(form);
    admitted
}

/// A member of `set` that stands for all of them, when they are atoms of one kind,
/// which the order of values keeps together.
fn only_kind(set: &Members) -> Option<&Value> {
    let (first, last) = (set.first()?, set.last()?);
    matches!(
        (first, last),
        (Value::Bool(_), Value::Bool(_))
            | (Value::Int(_), Value::Int(_))
            | (Value::Str(_), Value::Str(_))
            | (Value::Model(_), Value::Model(_))
    )
    .then_some(first)
}

impl Shape {
    /// The shape of the members of `set`, or `None` when some of them are not known
    /// to be comparable.
    fn of_members(set: &Members, tags: Tags) -> Option<Shape> {
        let mut shape = Shape::Any;
        shape.admits_all(set, tags).then_some(shape)
    }

    fn admits_all<'a>(&mut self, values: impl IntoIterator<Item = &'a Value>, tags: Tags) -> bool {
        values.into_iter().all(|value| self.admits(value, tags))
    }

    /// Whether `value` can be compared with every value of this shape, which then
    /// becomes the shape of `value` too.
    fn admits(&mut self, value: &Value, tags: Tags) -> bool {
        if matches!(self, Shape::Any) {
            *self = match value {
                Value::Bool(_) => Shape::Bool,
                Value::Int(_) => Shape::Int,
                Value::Str(_) => Shape::Str,
                Value::Set(_) => Shape::Set(Box::new(Shape::Any)),
                Value::Fn(_) => Shape::Function(Box::new(Shape::Any), Box::new(Shape::Any)),
                Value::Tuple(_) => Shape::Tuple(Vec::new()),
                Value::Record(_) => Shape::Record(Vec::new()),
                _ => Shape::Any,
            };
        }
        match (&mut *self, value) {
            (_, Value::Model(_))
            | (Shape::Bool, Value::Bool(_))
            | (Shape::Int, Value::Int(_))
            | (Shape::Str, Value::Str(_)) => true,
            (Shape::Set(members), Value::Set(set)) => match only_kind(set) {
                Some(atom) => members.admits(atom, tags),
                None => members.admits_all(set.iter(), tags),
            },
            (Shape::Function(domain, values), Value::Fn(entries)) => {
                domain.admits_all(entries.keys(), tags) && values.admits_all(entries.values(), tags)
            }
            (Shape::Function(domain, values), Value::Tuple(elements)) => {
                (elements.is_empty() || domain.becomes(Shape::Int))
                    && values.admits_all(elements.iter(), tags)
            }
            (Shape::Function(domain, values), Value::Record(fields)) => {
                (fields.is_empty() || domain.becomes(Shape::Str))
                    && values.admits_all(fields.values(), tags)
            }
            (Shape::Tuple(forms), Value::Tuple(elements)) => {
                forms_admit(forms, Parts::Elements(elements), tags)
            }
            (Shape::Record(forms), Value::Record(fields)) => {
                forms_admit(forms, Parts::Fields(fields), tags)
            }
            _ => false,
        }
    }

    /// Whether this is `atom`, or no kind yet and then becomes `atom`.
    fn becomes(&mut self, atom: Shape) -> bool {
        if matches!(self, Shape::Any) {
            *self = atom;
            return true;
        }
        *self == atom
    }

    /// Whether `value` can be compared with every value of this shape.
    fn accepts(&self, value: &Value) -> bool {
        match (self, value) {
            (Shape::Any, _)
            | (_, Value::Model(_))
            | (Shape::Bool, Value::Bool(_))
            | (Shape::Int, Value::Int(_))
            | (Shape::Str, Value::Str(_)) => true,
            (Shape::Set(members), Value::Set(set)) => match only_kind(set) {
                Some(atom) => members.accepts(atom),
                None => set.iter().all(|member| members.accepts(member)),
            },
            (Shape::Function(domain, values), Value::Fn(entries)) => entries
                .iter()
                .all(|(key, value)| domain.accepts(key) && values.accepts(value)),
            (Shape::Function(domain, values), Value::Tuple(elements)) => {
                (elements.is_empty() || matches!(**domain, Shape::Any | Shape::Int))
                    && elements.iter().all(|element| values.accepts(element))
            }
            (Shape::Function(domain, values), Value::Record(fields)) => {
                (fields.is_empty() || matches!(**domain, Shape::Any | Shape::Str))
                    && fields.values().all(|value| values.accepts(value))
            }
            (Shape::Tuple(forms), Value::Tuple(elements)) => {
                let parts = Parts::Elements(elements);
                forms.iter().all(|form| form.accepts(parts))
            }
            (Shape::Record(forms), Value::Record(fields)) => {
                let parts = Parts::Fields(fields);
                forms.iter().all(|form| form.accepts(parts))
            }
            _ => false,
        }
    }
}

/// What is known about the members of a set.
#[derive(Clone, Default)]
struct Facts {
    /// Their shape and how it reads tags, once asked for: `None` inside when they
    /// have no common one.
    shape: Option<Option<(Rc<Shape>, Tags)>>,
    /// A pattern every member is a tuple of.
    pattern: Option<TuplePattern>,
}

struct Kept {
    set: Weak<Members>,
    facts: Facts,
}

thread_local! {
    static KEPT: RefCell<Vec<Option<Kept>>> = const { RefCell::new(Vec::new()) };
}

fn slot(set: &Arc<Members>) -> usize {
    let address = Arc::as_ptr(set) as usize / std::mem::align_of::<Members>();
    (address ^ (address / KEPT_SETS)) % KEPT_SETS
}

fn known(set: &Arc<Members>) -> Option<Facts> {
    KEPT.with_borrow(|kept| {
        let kept = kept.get(slot(set))?.as_ref()?;
        std::ptr::eq(kept.set.as_ptr(), Arc::as_ptr(set)).then(|| kept.facts.clone())
    })
}

fn keep(set: &Arc<Members>, facts: Facts) {
    KEPT.with_borrow_mut(|kept| {
        if kept.is_empty() {
            kept.resize_with(KEPT_SETS, || None);
        }
        kept[slot(set)] = Some(Kept {
            set: Arc::downgrade(set),
            facts,
        });
    });
}

/// Whether `value` and the members of `set` are known to be comparable, each with
/// each, from the kinds of their parts alone. `shared` is `set` when it can be asked
/// about again.
pub(crate) fn all_comparable(set: &Members, shared: Option<&Arc<Members>>, value: &Value) -> bool {
    let facts = shared.and_then(known).unwrap_or_default();
    let shape = match facts.shape {
        Some(shape) => shape,
        None => {
            let shape = [Tags::Ignored, Tags::Read]
                .into_iter()
                .find_map(|tags| Some((Rc::new(Shape::of_members(set, tags)?), tags)));
            if let Some(set) = shared {
                keep(
                    set,
                    Facts {
                        shape: Some(shape.clone()),
                        ..facts
                    },
                );
            }
            shape
        }
    };
    shape.is_some_and(|(shape, _)| shape.accepts(value))
}

/// Whether every member of `set` is a tuple of the shape `pattern`, listed as one.
pub(crate) fn all_match(set: &Arc<Members>, pattern: &TuplePattern) -> bool {
    if set.len() <= FEW_MEMBERS {
        return set.iter().all(|member| is_tuple_of(member, pattern));
    }
    let facts = known(set).unwrap_or_default();
    if facts.pattern.as_ref() == Some(pattern) {
        return true;
    }
    let all = set.iter().all(|member| is_tuple_of(member, pattern));
    if all {
        keep(
            set,
            Facts {
                pattern: Some(pattern.clone()),
                ..facts
            },
        );
    }
    all
}

fn is_tuple_of(value: &Value, pattern: &TuplePattern) -> bool {
    match (pattern, value) {
        (TuplePattern::Name, _) => true,
        (TuplePattern::Tuple(parts), Value::Tuple(elements)) => {
            parts.len() == elements.len()
                && parts
                    .iter()
                    .zip(elements.iter())
                    .all(|(part, element)| is_tuple_of(element, part))
        }
        _ => false,
    }
}

/// `left \cup right`, with what is known about the larger set carried over when the
/// other adds few members.
pub(crate) fn union(left: Arc<Members>, right: Arc<Members>) -> Value {
    let (larger, added) = if left.len() < right.len() {
        (&right, &left)
    } else {
        (&left, &right)
    };
    let facts = (larger.len() > FEW_MEMBERS && added.len() <= FEW_MEMBERS)
        .then(|| known(larger))
        .flatten()
        .map(|facts| facts.with(added));
    let mut elements = Arc::unwrap_or_clone(left);
    elements.extend(Arc::unwrap_or_clone(right));
    let union = Arc::new(elements);
    if let Some(facts) = facts {
        keep(&union, facts);
    }
    Value::Set(union)
}

impl Facts {
    /// The facts about a set these are about with the members `added`.
    fn with(self, added: &Members) -> Facts {
        Facts {
            shape: match self.shape {
                Some(Some((mut shape, tags))) => Rc::make_mut(&mut shape)
                    .admits_all(added, tags)
                    .then_some(Some((shape, tags))),
                unknown_or_none => unknown_or_none,
            },
            pattern: self
                .pattern
                .filter(|pattern| added.iter().all(|member| is_tuple_of(member, pattern))),
        }
    }
}
