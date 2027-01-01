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
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::rc::Rc;
use std::sync::{Arc, Weak};

use super::compare::{Kind, atom_kind, cannot_compare, kind};
use crate::ast::{TuplePattern, Value};

type Members = BTreeSet<Value>;

/// The facts about a set with at most this many members are not kept, and at most
/// this many members may be left out of what is said about all of them.
pub(crate) const FEW_MEMBERS: usize = 4;

/// How many sets the facts are kept of at most. All are forgotten when half of these
/// are still in use.
const KEPT_SETS: usize = 16_384;

/// How many sets the facts are kept of before any are looked for that are gone.
const FEW_SETS: usize = 64;

/// An odd number whose product spreads the bits of a number over the upper half.
const MIXER: u64 = 0x9E37_79B9_7F4A_7C15;

/// How many of the shapes found last are looked at for one to share.
const LAST_SHAPES: usize = 8;

/// The most positions and fields one summary describes.
const DESCRIBED_PARTS: usize = 1024;

/// Values every two of which `=` can compare, or a model value without a type, which it
/// compares with anything: two that differ do so in a part both have, or in their domains,
/// and the parts there are of one `Shape` again.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Shape {
    /// Nothing but model values without a type so far.
    Any,
    /// Model values of the type that this character names.
    TypedModel(char),
    Bool,
    Int,
    Str,
    Set(Box<Shape>),
    /// Functions, with the shapes of the elements of their domains and of their values.
    Function(Box<Shape>, Box<Shape>),
    Tuple(Vec<Form>),
    Record(Vec<Form>),
}

/// Tuples of one length, or records with the same fields. Two forms of one domain
/// hold different texts at some position, as the messages of a protocol do in their
/// `type`.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Form {
    /// The fields, none for a tuple.
    fields: Rc<[Arc<str>]>,
    parts: Vec<Part>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Part {
    shape: Shape,
    texts: Texts,
}

/// Two bits for each string or model value seen, so that one whose bits are not both
/// here was not seen.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Texts(u128);

/// How a value stands to a shape.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Fit {
    /// It may not be comparable with every value of the shape.
    Unknown,
    /// It is comparable with them, and the shape says less than it does.
    New,
    /// It is of the shape already.
    Same,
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

    fn fields(self) -> Rc<[Arc<str>]> {
        match self {
            Parts::Elements(_) => Rc::new([]),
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

impl Texts {
    const NONE: Texts = Texts(0);
    /// Nothing is known not to have been seen.
    const ALL: Texts = Texts(u128::MAX);

    /// The text of a string or a model value.
    fn of(value: &Value) -> Option<Texts> {
        let (Value::Str(text) | Value::Model(text)) = value else {
            return None;
        };
        let hash = text.bytes().fold(text.len() as u64 + 1, |hash, byte| {
            (hash ^ u64::from(byte)).wrapping_mul(MIXER).rotate_left(23)
        });
        Some(Texts(1 << (hash % 64) | 1 << (64 + (hash >> 32) % 64)))
    }

    fn include(self, text: Texts) -> bool {
        self.0 & text.0 == text.0
    }

    fn with(self, text: Texts) -> Texts {
        Texts(self.0 | text.0)
    }

    /// Whether no text has been seen by both.
    fn are_apart_from(self, other: Texts) -> bool {
        let both = self.0 & other.0;
        both as u64 == 0 || both >> 64 == 0
    }
}

impl Part {
    /// Whether every value seen here differs from `value` as a string or model value.
    fn differs_from(&self, value: &Value) -> bool {
        self.shape.holds_texts()
            && self.texts != Texts::ALL
            && self.shape.fit(value) != Fit::Unknown
            && Texts::of(value).is_some_and(|text| !self.texts.include(text))
    }

    /// Whether `value` is no text, or one of those seen here.
    fn has_seen(&self, value: &Value) -> bool {
        self.texts == Texts::ALL || Texts::of(value).is_none_or(|text| self.texts.include(text))
    }
}

impl Form {
    fn has_domain_of(&self, value: Parts) -> bool {
        self.parts.len() == value.len()
            && match value {
                Parts::Elements(_) => true,
                Parts::Fields(fields) => self.fields.iter().eq(fields.keys()),
            }
    }

    /// How a tuple or record with the domain of this form stands to it.
    fn fit(&self, value: Parts) -> Fit {
        let mut fit = Fit::Same;
        value.all(|position, part| {
            fit = fit.min(self.parts[position].shape.fit(part));
            fit != Fit::Unknown
        });
        match fit {
            Fit::Unknown if !value.all(|at, part| !self.parts[at].differs_from(part)) => Fit::New,
            Fit::Same if !value.all(|at, part| self.parts[at].has_seen(part)) => Fit::New,
            fit => fit,
        }
    }

    /// Whether the parts of the value are of the shapes here.
    fn accepts_parts(&self, value: Parts) -> bool {
        value.all(|at, part| self.parts[at].shape.fit(part) != Fit::Unknown)
    }

    fn admits(&mut self, value: Parts, room: &mut usize) -> bool {
        value.all(|position, value| {
            let part = &mut self.parts[position];
            part.texts = Texts::of(value).map_or(part.texts, |text| part.texts.with(text));
            part.shape.admits(value, room)
        })
    }
}

/// How a tuple or record stands to values of `forms`.
fn fit_forms(forms: &[Form], value: Parts) -> Fit {
    let fits = forms
        .iter()
        .filter(|form| form.has_domain_of(value))
        .map(|form| form.fit(value));
    let mut best = Fit::New;
    for fit in fits {
        if fit == Fit::Unknown {
            return fit;
        }
        best = best.max(fit);
    }
    best
}

/// Makes one of `forms` the form of a tuple or record that can be compared with all
/// of them.
fn forms_admit(forms: &mut Vec<Form>, value: Parts, room: &mut usize) -> bool {
    let own = forms
        .iter_mut()
        .find(|form| form.has_domain_of(value) && form.accepts_parts(value));
    if let Some(form) = own {
        return form.admits(value, room);
    }
    let Some(left) = room.checked_sub(value.len() + 1) else {
        return false;
    };
    *room = left;
    let part = Part {
        shape: Shape::Any,
        texts: Texts::NONE,
    };
    let mut form = Form {
        fields: value.fields(),
        parts: vec![part; value.len()],
    };
    let admitted = form.admits(value, room);
    forms.push(form);
    admitted
}

/// Forgets the texts that are not needed to tell the forms of one domain apart, so
/// that a value with a new text elsewhere changes nothing.
fn forget_texts(forms: &mut [Form]) {
    let needed: Vec<Option<usize>> = forms.iter().map(|form| telling_part(form, forms)).collect();
    for (form, needed) in forms.iter_mut().zip(needed) {
        for (position, part) in form.parts.iter_mut().enumerate() {
            part.shape.forget_texts();
            if needed.is_none_or(|needed| needed != position) {
                part.texts = Texts::ALL;
            }
        }
    }
}

/// The position with the fewest texts at which all forms with the domain of `form`
/// hold different ones, when there are several.
fn telling_part(form: &Form, forms: &[Form]) -> Option<usize> {
    let alike: Vec<&Form> = forms
        .iter()
        .filter(|other| other.parts.len() == form.parts.len() && other.fields == form.fields)
        .collect();
    let tells = |position: &usize| {
        let shapes = || alike.iter().map(|form| &form.parts[*position].shape);
        let typed = shapes().find(|shape| **shape != Shape::Any);
        shapes().all(|shape| shape.holds_texts() && (*shape == Shape::Any || Some(shape) == typed))
            && alike.iter().enumerate().all(|(index, form)| {
                let texts = form.parts[*position].texts;
                alike[index + 1..]
                    .iter()
                    .all(|other| texts.are_apart_from(other.parts[*position].texts))
            })
    };
    let texts = |position: &usize| -> u32 {
        alike
            .iter()
            .map(|form| form.parts[*position].texts.0.count_ones())
            .sum()
    };
    (alike.len() > 1)
        .then(|| (0..form.parts.len()).filter(tells).min_by_key(texts))
        .flatten()
}

/// A member of `set` that stands for all of them, when they are atoms of one kind,
/// which the order of values keeps together.
fn only_kind(set: &Members) -> Option<&Value> {
    atom_kind(set).and(set.first())
}

impl Shape {
    /// Whether the values are compared by their [`Texts`]: strings, or model values of one
    /// type or of none.
    fn holds_texts(&self) -> bool {
        matches!(self, Shape::Any | Shape::Str | Shape::TypedModel(_))
    }

    /// How this stands to values of the shape `atom`.
    fn fit_atom(&self, atom: Shape) -> Fit {
        match self {
            Shape::Any => Fit::New,
            shape if *shape == atom => Fit::Same,
            _ => Fit::Unknown,
        }
    }

    fn fit_all<'a>(&self, values: impl IntoIterator<Item = &'a Value>) -> Fit {
        let mut fit = Fit::Same;
        for value in values {
            fit = fit.min(self.fit(value));
            if fit == Fit::Unknown {
                break;
            }
        }
        fit
    }

    fn fit(&self, value: &Value) -> Fit {
        match (self, value) {
            (shape, Value::Model(_)) => match kind(value) {
                Kind::TypedModel(letter) => shape.fit_atom(Shape::TypedModel(letter)),
                _ => Fit::Same,
            },
            (Shape::Bool, Value::Bool(_))
            | (Shape::Int, Value::Int(_))
            | (Shape::Str, Value::Str(_)) => Fit::Same,
            (Shape::Any, _) => Fit::New,
            (Shape::Set(members), Value::Set(set)) => match only_kind(set) {
                Some(atom) => members.fit(atom),
                None => members.fit_all(set.iter()),
            },
            (Shape::Function(domain, values), Value::Fn(entries)) => domain
                .fit_all(entries.keys())
                .min(values.fit_all(entries.values())),
            (Shape::Function(domain, values), Value::Tuple(elements)) if !elements.is_empty() => {
                domain
                    .fit_atom(Shape::Int)
                    .min(values.fit_all(elements.iter()))
            }
            (Shape::Function(domain, values), Value::Record(fields)) if !fields.is_empty() => {
                domain
                    .fit_atom(Shape::Str)
                    .min(values.fit_all(fields.values()))
            }
            (Shape::Function(..), Value::Tuple(_) | Value::Record(_)) => Fit::Same,
            (Shape::Tuple(forms), Value::Tuple(elements)) => {
                fit_forms(forms, Parts::Elements(elements))
            }
            (Shape::Record(forms), Value::Record(fields)) => {
                fit_forms(forms, Parts::Fields(fields))
            }
            _ => Fit::Unknown,
        }
    }

    fn admits_all<'a>(
        &mut self,
        values: impl IntoIterator<Item = &'a Value>,
        room: &mut usize,
    ) -> bool {
        values.into_iter().all(|value| self.admits(value, room))
    }

    /// Whether `value` can be compared with every value of this shape, which then
    /// becomes the shape of `value` too. `room` is how many more parts it may
    /// describe.
    fn admits(&mut self, value: &Value, room: &mut usize) -> bool {
        match self.fit(value) {
            Fit::Unknown => return false,
            Fit::Same => return true,
            Fit::New => {}
        }
        if matches!(self, Shape::Any) {
            *self = match value {
                Value::Model(_) => match kind(value) {
                    Kind::TypedModel(letter) => Shape::TypedModel(letter),
                    _ => return true,
                },
                Value::Bool(_) => Shape::Bool,
                Value::Int(_) => Shape::Int,
                Value::Str(_) => Shape::Str,
                Value::Set(_) => Shape::Set(Box::new(Shape::Any)),
                Value::Fn(_) => Shape::Function(Box::new(Shape::Any), Box::new(Shape::Any)),
                Value::Tuple(_) => Shape::Tuple(Vec::new()),
                Value::Record(_) => Shape::Record(Vec::new()),
                _ => return false,
            };
        }
        match (&mut *self, value) {
            (Shape::Set(members), Value::Set(set)) => match only_kind(set) {
                Some(atom) => members.admits(atom, room),
                None => members.admits_all(set.iter(), room),
            },
            (Shape::Function(domain, values), Value::Fn(entries)) => {
                domain.admits_all(entries.keys(), room) && values.admits_all(entries.values(), room)
            }
            (Shape::Function(domain, values), Value::Tuple(elements)) => {
                **domain = Shape::Int;
                values.admits_all(elements.iter(), room)
            }
            (Shape::Function(domain, values), Value::Record(fields)) => {
                **domain = Shape::Str;
                values.admits_all(fields.values(), room)
            }
            (Shape::Tuple(forms), Value::Tuple(elements)) => {
                forms_admit(forms, Parts::Elements(elements), room)
            }
            (Shape::Record(forms), Value::Record(fields)) => {
                forms_admit(forms, Parts::Fields(fields), room)
            }
            _ => true,
        }
    }

    fn forget_texts(&mut self) {
        match self {
            Shape::Any | Shape::Bool | Shape::Int | Shape::Str | Shape::TypedModel(_) => {}
            Shape::Set(members) => members.forget_texts(),
            Shape::Function(domain, values) => {
                domain.forget_texts();
                values.forget_texts();
            }
            Shape::Tuple(forms) | Shape::Record(forms) => forget_texts(forms),
        }
    }
}

/// What the members of a set have in common.
#[derive(Clone)]
struct Summary {
    /// The shape of all members but the `others`.
    shape: Rc<Shape>,
    /// A few members that may not be comparable with the rest.
    others: Vec<Value>,
    /// How many more parts `shape` may describe.
    room: usize,
}

impl Summary {
    /// The members met first decide the shape, so that one member unlike the rest
    /// spoils it from one end of the set only.
    fn of(set: &Members) -> Option<Summary> {
        Summary::of_members(set.iter()).or_else(|| Summary::of_members(set.iter().rev()))
    }

    fn of_members<'a>(mut members: impl Iterator<Item = &'a Value>) -> Option<Summary> {
        let mut summary = Summary {
            shape: Rc::new(Shape::Any),
            others: Vec::new(),
            room: DESCRIBED_PARTS,
        };
        members
            .all(|member| summary.admits(member))
            .then(|| summary.without_texts())
    }

    fn admits(&mut self, member: &Value) -> bool {
        match self.shape.fit(member) {
            Fit::Same => true,
            Fit::New => Rc::make_mut(&mut self.shape).admits(member, &mut self.room),
            Fit::Unknown => {
                if !self.others.contains(member) {
                    self.others.push(member.clone());
                }
                self.others.len() <= FEW_MEMBERS
            }
        }
    }

    fn without_texts(mut self) -> Summary {
        Rc::make_mut(&mut self.shape).forget_texts();
        self.shape = met_before(self.shape);
        self
    }

    /// Whether `value` can be compared with every member.
    fn accepts(&self, value: &Value) -> bool {
        self.shape.fit(value) != Fit::Unknown
            && !self.others.iter().any(|other| cannot_compare(other, value))
    }

    /// The summary with the members `added`, or `None` when they do not fit in.
    fn with(&self, added: &Members) -> Option<Summary> {
        let mut summary = self.clone();
        let admitted = added.iter().all(|member| summary.admits(member));
        let changed = !Rc::ptr_eq(&summary.shape, &self.shape);
        admitted.then(|| match changed {
            true => summary.without_texts(),
            false => summary,
        })
    }
}

/// The members of two sets that may not be comparable with each other: every other
/// member of one can be compared with every other member of the other.
pub(crate) struct Unlike<'a> {
    set: &'a Members,
    /// The members of the first set that may not be comparable with the rest of it, in
    /// order.
    odd: Vec<&'a Value>,
    /// The members of `set` that may not be comparable with that rest.
    apart: Vec<&'a Value>,
}

impl<'a> Unlike<'a> {
    pub(crate) fn between(whole: &'a Members, set: &'a Members) -> Self {
        let (mut shape, mut room) = (Shape::Any, usize::MAX);
        let odd = whole
            .iter()
            .filter(|member| !shape.admits(member, &mut room))
            .collect();
        let apart = set
            .iter()
            .filter(|member| shape.fit(member) == Fit::Unknown)
            .collect();
        Unlike { set, odd, apart }
    }

    /// The members of the second set to compare with `value`, a member of the first.
    pub(crate) fn members_for(&self, value: &Value) -> impl Iterator<Item = &'a Value> {
        let all = self.odd.binary_search(&value).is_ok();
        let (every, some) = match all {
            true => (Some(self.set.iter()), None),
            false => (None, Some(self.apart.clone())),
        };
        every
            .into_iter()
            .flatten()
            .chain(some.into_iter().flatten())
    }
}

/// `shape`, or the one of the last few that is equal to it, as the sets of a run
/// mostly have the same few shapes.
fn met_before(shape: Rc<Shape>) -> Rc<Shape> {
    SHAPES.with_borrow_mut(|shapes| {
        if let Some(same) = shapes.iter().find(|other| **other == shape) {
            return same.clone();
        }
        shapes.truncate(LAST_SHAPES - 1);
        shapes.push_front(shape.clone());
        shape
    })
}

/// How many atoms and collections a short value is made of at most. What members have in common is found from the
/// whole of each and compared with the whole of a value, where comparing two values mostly ends
/// at the first atoms that differ.
const SHORT_VALUE: usize = 16;

/// Whether `value` is made of at most [`SHORT_VALUE`] atoms and collections, where a set of
/// atoms counts as one.
fn is_short(value: &Value) -> bool {
    atoms_left(value, SHORT_VALUE).is_some()
}

/// What is left of `room` after the atoms and collections of `value`, if it has no more.
fn atoms_left(value: &Value, room: usize) -> Option<usize> {
    let left = room.checked_sub(1)?;
    match value {
        Value::Tuple(parts) => parts
            .iter()
            .try_fold(left, |left, part| atoms_left(part, left)),
        Value::Record(fields) => fields
            .values()
            .try_fold(left, |left, part| atoms_left(part, left)),
        Value::Fn(entries) => entries.iter().try_fold(left, |left, (key, part)| {
            atoms_left(part, atoms_left(key, left)?)
        }),
        Value::Set(members) if atom_kind(members).is_none() => members
            .iter()
            .try_fold(left, |left, member| atoms_left(member, left)),
        _ => Some(left),
    }
}

/// How often a small set is scanned before its members are looked at for what they have in
/// common, which costs about as much as a few scans.
const SCANS: u8 = 4;

/// What is known about the members of a set.
#[derive(Clone, Default)]
struct Facts {
    /// Their summary, once asked for: `None` inside when they have too little in
    /// common.
    summary: Option<Rc<Option<Summary>>>,
    /// A pattern every member is a tuple of.
    pattern: Option<Rc<TuplePattern>>,
    /// A set all of them are members of, which may be asked instead, as many such
    /// sets can be made of the same one.
    whole: Option<Weak<Members>>,
    /// Whether the set was asked about.
    asked: bool,
    /// How often a small set was scanned, at most [`SCANS`].
    scans: u8,
    /// Whether the members of a small set scanned so often are short enough for a summary.
    is_short: bool,
}

struct Kept {
    set: Weak<Members>,
    facts: Facts,
}

/// The facts about sets, by the address of each.
#[derive(Default)]
struct Table {
    sets: HashMap<*const Members, Kept>,
    /// How many sets there may be before those that are gone are looked for.
    room: usize,
}

impl Table {
    fn put(&mut self, kept: Kept) {
        if self.sets.len() >= self.room {
            self.sets.retain(|_, kept| kept.set.strong_count() > 0);
            if 2 * self.sets.len() > KEPT_SETS {
                self.sets.clear();
            }
            self.room = (2 * self.sets.len()).max(FEW_SETS);
        }
        self.sets.insert(kept.set.as_ptr(), kept);
    }
}

thread_local! {
    static SHAPES: RefCell<VecDeque<Rc<Shape>>> = const { RefCell::new(VecDeque::new()) };
    static KEPT: RefCell<Table> = RefCell::default();
}

fn known(set: &Arc<Members>) -> Option<Facts> {
    KEPT.with_borrow(|kept| Some(kept.sets.get(&Arc::as_ptr(set))?.facts.clone()))
}

fn keep(set: &Arc<Members>, facts: Facts) {
    let set = Arc::downgrade(set);
    KEPT.with_borrow_mut(|kept| kept.put(Kept { set, facts }));
}

fn summary(set: &Arc<Members>) -> Rc<Option<Summary>> {
    let facts = known(set).unwrap_or_default();
    if let Some(summary) = facts.summary {
        return summary;
    }
    let summary = facts
        .larger_set(set)
        .and_then(|whole| among(summary(&whole), set))
        .unwrap_or_else(|| Rc::new(Summary::of(set)));
    keep(
        set,
        Facts {
            summary: Some(summary.clone()),
            ..facts
        },
    );
    summary
}

/// The summary of the set `part` of the members `summary` is about, or `None` where
/// those have too little in common, as those of `part` may have more.
fn among(summary: Rc<Option<Summary>>, part: &Members) -> Option<Rc<Option<Summary>>> {
    let known = summary.as_ref().as_ref()?;
    if known.others.iter().all(|other| part.contains(other)) {
        return Some(summary);
    }
    let mut fewer = known.clone();
    fewer.others.retain(|other| part.contains(other));
    Some(Rc::new(Some(fewer)))
}

/// Whether `value` can be compared with every member of `set`, as far as the kinds of
/// their parts tell.
pub(crate) fn all_comparable(set: &Arc<Members>, value: &Value) -> bool {
    let summary = summary(set);
    summary
        .as_ref()
        .as_ref()
        .is_some_and(|summary| summary.accepts(value))
}

/// Whether `set` was asked about before.
pub(crate) fn is_asked_about(set: &Arc<Members>) -> bool {
    known(set).is_some_and(|facts| facts.asked || facts.summary.is_some())
}

/// Whether `set` was asked about before, which it is from now on.
pub(crate) fn was_asked(set: &Arc<Members>) -> bool {
    let before = is_asked_about(set);
    if !before {
        let asked = true;
        let facts = known(set).unwrap_or_default();
        keep(set, Facts { asked, ..facts });
    }
    before
}

/// `all_comparable` for a set asked about before, `false` the first time, so that a
/// set asked about once is not read whole.
pub(crate) fn all_comparable_once_asked(set: &Arc<Members>, value: &Value) -> bool {
    let whole = known(set).and_then(|facts| facts.larger_set(set));
    let whole_was_asked = whole.is_some_and(|whole| was_asked(&whole));
    (was_asked(set) || whole_was_asked) && all_comparable(set, value)
}

/// `all_comparable` for a set of a few members, `false` while comparing each of them with `value`
/// costs less: the first times, and where the members or `value` are not short.
pub(crate) fn all_comparable_once_scanned(set: &Arc<Members>, value: &Value) -> bool {
    let scanned = KEPT.with_borrow_mut(|kept| {
        let facts = &mut kept.sets.get_mut(&Arc::as_ptr(set))?.facts;
        if facts.scans < SCANS {
            facts.scans += 1;
            facts.is_short = set.iter().next_back().is_some_and(is_short);
            return Some(None);
        }
        Some(facts.is_short.then(|| facts.summary.clone()))
    });
    let Some(scanned) = scanned else {
        let scans = 1;
        let facts = Facts {
            scans,
            ..Facts::default()
        };
        keep(set, facts);
        return false;
    };
    scanned.is_some_and(|known| {
        let has_too_little_in_common = known.as_ref().is_some_and(|summary| summary.is_none());
        !has_too_little_in_common
            && is_short(value)
            && (known.unwrap_or_else(|| summary(set)).as_ref().as_ref())
                .is_some_and(|summary| summary.accepts(value))
    })
}

/// Whether the members of `set` can be compared with each other, as far as the kinds
/// of their parts tell.
pub(crate) fn all_differ(set: &Arc<Members>) -> bool {
    let summary = summary(set);
    summary
        .as_ref()
        .as_ref()
        .is_some_and(|summary| summary.others.is_empty())
}

/// `all_differ` for a set asked about before, `false` the first time.
pub(crate) fn all_differ_once_asked(set: &Arc<Members>) -> bool {
    was_asked(set) && all_differ(set)
}

/// Whether every member of `set` is a tuple of the shape `pattern`, listed as one.
pub(crate) fn all_match(set: &Arc<Members>, pattern: &TuplePattern) -> bool {
    if set.len() <= FEW_MEMBERS {
        return set.iter().all(|member| is_tuple_of(member, pattern));
    }
    let facts = known(set).unwrap_or_default();
    if facts.pattern.as_deref() == Some(pattern) {
        return true;
    }
    let all = facts
        .larger_set(set)
        .is_some_and(|whole| all_match(&whole, pattern))
        || set.iter().all(|member| is_tuple_of(member, pattern));
    if all {
        keep(
            set,
            Facts {
                pattern: Some(Rc::new(pattern.clone())),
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

/// `left \cup right`, with what is known about the larger set carried over. When the
/// other adds more than a few members, only a summary they fit in is worth it.
pub(crate) fn union(left: Arc<Members>, right: Arc<Members>) -> Value {
    let (larger, added) = if left.len() < right.len() {
        (&right, &left)
    } else {
        (&left, &right)
    };
    let facts = (larger.len() > FEW_MEMBERS)
        .then(|| known(larger))
        .flatten()
        .map(|facts| facts.with(added))
        .filter(|facts| added.len() <= FEW_MEMBERS || facts.has_summary());
    let mut elements = Arc::unwrap_or_clone(left);
    elements.extend(Arc::unwrap_or_clone(right));
    let union = Arc::new(elements);
    if let Some(facts) = facts {
        keep(&union, facts);
    }
    Value::Set(union)
}

/// `part`, some of the members of `whole`, with what is known about all of them. Atoms
/// of one kind need no facts, but a summary made for others among them is kept for the
/// sets made from `part`.
pub(crate) fn subset(whole: &Arc<Members>, part: Members) -> Value {
    let part = Arc::new(part);
    if part.len() <= FEW_MEMBERS {
        return Value::Set(part);
    }
    let facts = known(whole).unwrap_or_default();
    if facts.has_summary() || only_kind(&part).is_none() {
        let largest = facts.larger_set(&part).unwrap_or_else(|| whole.clone());
        let facts = Facts {
            summary: facts.summary.and_then(|summary| among(summary, &part)),
            whole: Some(Arc::downgrade(&largest)),
            ..facts
        };
        keep(&part, facts);
    }
    Value::Set(part)
}

impl Facts {
    fn has_summary(&self) -> bool {
        matches!(self.summary.as_deref(), Some(Some(_)))
    }

    /// The set these facts are to be found for instead of `set`: one with all its
    /// members and not many more.
    fn larger_set(&self, set: &Members) -> Option<Arc<Members>> {
        let whole = self.whole.as_ref()?.upgrade()?;
        (whole.len() <= 2 * set.len()).then_some(whole)
    }

    /// The facts about a set these are about with the members `added`. A summary they
    /// do not fit in is made anew when the set was asked about.
    fn with(self, added: &Members) -> Facts {
        let had_summary = self.summary.is_some();
        let summary = self.summary.and_then(|summary| match summary.as_ref() {
            Some(known) if known.shape.fit_all(added) != Fit::Same => {
                known.with(added).map(|grown| Rc::new(Some(grown)))
            }
            _ => Some(summary),
        });
        Facts {
            asked: self.asked && (summary.is_some() || !had_summary),
            summary,
            pattern: self
                .pattern
                .filter(|pattern| added.iter().all(|member| is_tuple_of(member, pattern))),
            whole: None,
            scans: self.scans,
            is_short: self.is_short && added.iter().next_back().is_none_or(is_short),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pairs(numbers: std::ops::Range<i64>) -> Arc<Members> {
        let pair = |n| Value::tuple(vec![Value::Int(n), Value::Int(0)]);
        Arc::new(numbers.map(pair).collect())
    }

    fn members(set: Value) -> Arc<Members> {
        match set {
            Value::Set(set) => set,
            other => panic!("not a set: {other:?}"),
        }
    }

    #[test]
    fn a_union_that_adds_many_members_keeps_the_summary() {
        let set = pairs(0..100);
        assert!(all_differ(&set));
        let grown = members(union(set, pairs(50..150)));
        assert_eq!(grown.len(), 150);
        assert!(known(&grown).is_some_and(|facts| facts.has_summary()));
    }

    #[test]
    fn a_union_that_adds_many_members_of_another_kind_starts_anew() {
        let set = pairs(0..100);
        assert!(all_differ(&set));
        let mixed = (0..6).map(|n| Value::tuple(vec![Value::Int(n), Value::Str("a".into())]));
        let grown = members(union(set, Arc::new(mixed.collect())));
        assert!(known(&grown).is_none());
    }

    /// Messages whose bodies cannot be compared, told apart by their tags.
    fn tagged(tags: [Value; 2]) -> Arc<Members> {
        let bodies = [Value::Int(1), Value::Str("a".into())];
        let message = |(tag, body)| Value::tuple(vec![tag, body]);
        Arc::new(tags.into_iter().zip(bodies).map(message).collect())
    }

    #[test]
    fn typed_model_values_tell_forms_apart_when_they_have_one_type() {
        let model = |name: &str| Value::Model(name.into());
        assert!(all_differ(&tagged([model("m_req"), model("m_ack")])));
        assert!(all_differ(&tagged([model("m_req"), model("ack")])));
        assert!(!all_differ(&tagged([model("m_req"), model("n_ack")])));
        assert!(!all_differ(&tagged([
            model("m_req"),
            Value::Str("ack".into())
        ])));
    }

    #[test]
    fn a_subset_of_atoms_keeps_the_summary_made_for_two_kinds() {
        let none = Value::Model("none".into());
        let numbers = || (0..100).map(Value::Int).collect::<Members>();
        let mut with_none = numbers();
        with_none.insert(none);
        let with_none = Arc::new(with_none);
        assert!(all_differ(&with_none));
        let fewer = members(subset(&with_none, numbers()));
        assert!(known(&fewer).is_some_and(|facts| facts.has_summary()));
    }

    #[test]
    fn nothing_is_kept_about_a_subset_of_atoms_of_one_kind() {
        let numbers = Arc::new((0..100).map(Value::Int).collect::<Members>());
        let fewer = members(subset(&numbers, (0..99).map(Value::Int).collect()));
        assert!(known(&fewer).is_none());
        let fewer = members(subset(&pairs(0..100), pairs(0..99).as_ref().clone()));
        assert!(known(&fewer).is_some());
    }

    #[test]
    fn a_set_that_shrank_many_times_is_asked_about_without_deep_recursion() {
        let shrink = || {
            let pair = |n| Value::tuple(vec![Value::Int(n), Value::Int(0)]);
            let mut sets = vec![Arc::new((0..2_000).map(pair).collect::<Members>())];
            for n in 0..999 {
                let last = &sets[sets.len() - 1];
                let mut fewer = last.as_ref().clone();
                fewer.remove(&pair(n));
                match subset(last, fewer) {
                    Value::Set(set) => sets.push(set),
                    other => panic!("not a set: {other:?}"),
                }
            }
            all_differ(&sets[sets.len() - 1])
        };
        let asked = std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(shrink)
            .unwrap();
        assert!(asked.join().unwrap());
    }
}
