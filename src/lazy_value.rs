//! Sets and functions built from an infinite set, held as the parts they are
//! built from. A set of functions between finite sets that has too many elements
//! to list is held in the same way.
//!
//! `{n \in Nat : P}`, `SUBSET Nat` or `[n \in Nat |-> e]` has no finite list of
//! elements, so its value is its parts: the values of the sets it is built from
//! and, for an expression with a bound name, the expression with the values and
//! definitions it reads. Such a value may be bound to a parameter, held in a tuple
//! or a constant and read back without losing anything. [`crate::eval`] decides
//! membership in it from the parts, and enumerates it only where a construct needs
//! elements.
//!
//! Two of these values with the same parts are equal. With different parts they may
//! still be the same set, which comparing the parts cannot tell, so `==` and the
//! ordering that a `BTreeSet` or `BTreeMap` uses note such a comparison
//! ([`take_undecided`]) and the evaluator turns it into an error: a comparison
//! that no code decided first ends the evaluation instead of giving a guess.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

use crate::ast::{DefinitionMap, Env, Expr, Value};
use crate::checker::format_value;
use crate::eval::{STACK_GROWTH, STACK_RED_ZONE};

/// The level of the state that an expression is evaluated in, and how many steps that state is
/// ahead of the one that constants have the level of.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LevelRead {
    pub level: i64,
    pub ahead: i64,
}

/// The state that `Trace` ends with where an expression is evaluated, apart from the values that
/// the state has: the stored state the search is at, whether the state is a successor of that
/// one, and the states left on the way to a next state. `at_step_start` ends it with the first
/// of those left, as for a constant, which has the same value on both sides of a step.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct TracePosition {
    pub current: Option<usize>,
    pub at_successor: bool,
    pub left_for_next_state: Vec<Vec<Value>>,
    pub at_step_start: bool,
}

/// An expression with one name left open, and the values and definitions the rest
/// of it reads. `level` and `trace` are those it was made at, if it reads them.
#[derive(Debug, Clone)]
pub struct Closure {
    pub param: Arc<str>,
    pub body: Arc<Expr>,
    pub env: Env,
    pub defs: DefinitionMap,
    pub level: Option<LevelRead>,
    pub trace: Option<TracePosition>,
}

impl PartialEq for Closure {
    fn eq(&self, other: &Self) -> bool {
        self.param == other.param
            && self.body == other.body
            && self.env.iter().eq(other.env.iter())
            && self.defs == other.defs
            && self.level == other.level
            && self.trace == other.trace
    }
}

/// A set built from an infinite set, by the operator that builds it, or a set of
/// functions that is too large to list.
#[derive(Debug, Clone, PartialEq)]
pub enum LazySet {
    /// `Seq(S)`
    Sequences(Value),
    /// `SUBSET S`
    Subsets(Value),
    /// `[S -> T]`
    Functions(Value, Value),
    /// `S \X T`
    Product(Vec<Value>),
    /// `[a : S, b : T]`
    Records(BTreeMap<Arc<str>, Value>),
    /// `{x \in S : P}`
    Filter(Value, Closure),
    /// `{e : x \in S}`
    Image(Value, Closure),
    /// `S \cup T`
    Union(Value, Value),
    /// `S \cap T`
    Intersection(Value, Value),
    /// `S \ T`
    Difference(Value, Value),
    /// `UNION S`
    UnionOf(Value),
}

/// `[x \in S |-> e]` for a set `S` that is not enumerated, `updates` holding the
/// values `EXCEPT` gave it.
#[derive(Debug, Clone, PartialEq)]
pub struct LazyFunction {
    pub domain: Value,
    pub values: Closure,
    pub updates: BTreeMap<Value, Value>,
}

static ANY_BUILT: AtomicBool = AtomicBool::new(false);
static ANY_UNDECIDED: AtomicBool = AtomicBool::new(false);

thread_local! {
    static UNDECIDED: RefCell<Option<String>> = const { RefCell::new(None) };
}

impl Closure {
    fn values(&self) -> impl Iterator<Item = &Value> {
        self.env.iter().map(|(_, value)| value)
    }
}

impl LazyFunction {
    /// The values it holds, with those its bound expression reads.
    pub(crate) fn held(&self) -> Vec<&Value> {
        let updates = self.updates.iter().flat_map(|(key, value)| [key, value]);
        std::iter::once(&self.domain)
            .chain(self.values.values())
            .chain(updates)
            .collect()
    }
}

impl LazySet {
    /// The values it holds, with those its bound expression reads.
    pub(crate) fn held(&self) -> Vec<&Value> {
        let mut held = self.parts();
        if let LazySet::Filter(_, closure) | LazySet::Image(_, closure) = self {
            held.extend(closure.values());
        }
        held
    }

    pub fn into_value(self) -> Value {
        ANY_BUILT.store(true, Relaxed);
        Value::LazySet(Arc::new(self))
    }

    fn parts(&self) -> Vec<&Value> {
        match self {
            LazySet::Sequences(set)
            | LazySet::Subsets(set)
            | LazySet::Filter(set, _)
            | LazySet::Image(set, _)
            | LazySet::UnionOf(set) => vec![set],
            LazySet::Functions(left, right)
            | LazySet::Union(left, right)
            | LazySet::Intersection(left, right)
            | LazySet::Difference(left, right) => vec![left, right],
            LazySet::Product(sets) => sets.iter().collect(),
            LazySet::Records(fields) => fields.values().collect(),
        }
    }

    /// Whether the set has infinitely many elements whatever its bound expressions
    /// say, so no finite set equals it.
    pub fn is_infinite(&self) -> bool {
        let product = |mut sets: Vec<&Value>| {
            sets.iter().any(|set| is_infinite_set(set))
                && sets
                    .drain(..)
                    .all(|set| is_infinite_set(set) || has_an_element(set))
        };
        match self {
            LazySet::Sequences(set) => is_infinite_set(set) || has_an_element(set),
            LazySet::Subsets(set) => is_infinite_set(set),
            LazySet::Functions(domain, codomain) => {
                (is_infinite_set(domain)
                    && (is_infinite_set(codomain) || has_two_elements(codomain)))
                    || (is_infinite_set(codomain) && has_an_element(domain))
            }
            LazySet::Product(sets) => product(sets.iter().collect()),
            LazySet::Records(fields) => product(fields.values().collect()),
            LazySet::Union(left, right) => is_infinite_set(left) || is_infinite_set(right),
            LazySet::Difference(left, right) => {
                is_infinite_set(left) && matches!(right, Value::Set(_))
            }
            LazySet::Filter(..)
            | LazySet::Image(..)
            | LazySet::Intersection(..)
            | LazySet::UnionOf(_) => false,
        }
    }
}

/// Runs `step`, one level of a walk through sets built from sets, on a new stack
/// segment when the current one runs out: a recursive operator nests them as deep
/// as it recurses.
pub(crate) fn one_level<T>(step: impl FnOnce() -> T) -> T {
    stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, step)
}

impl Drop for LazySet {
    fn drop(&mut self) {
        let parts: Vec<Value> = match self {
            LazySet::Sequences(set)
            | LazySet::Subsets(set)
            | LazySet::Filter(set, _)
            | LazySet::Image(set, _)
            | LazySet::UnionOf(set) => vec![take(set)],
            LazySet::Functions(left, right)
            | LazySet::Union(left, right)
            | LazySet::Intersection(left, right)
            | LazySet::Difference(left, right) => vec![take(left), take(right)],
            LazySet::Product(sets) => std::mem::take(sets),
            LazySet::Records(fields) => std::mem::take(fields).into_values().collect(),
        };
        one_level(|| drop(parts));
    }
}

impl Drop for Closure {
    fn drop(&mut self) {
        let env = std::mem::take(&mut self.env);
        one_level(|| drop(env));
    }
}

fn take(value: &mut Value) -> Value {
    std::mem::replace(value, Value::Bool(false))
}

impl LazyFunction {
    pub fn into_value(self) -> Value {
        ANY_BUILT.store(true, Relaxed);
        Value::LazyFn(Arc::new(self))
    }
}

/// Whether the parts of `set` show that it has two elements.
fn has_two_elements(set: &Value) -> bool {
    let one_has_two = |sets: &mut dyn Iterator<Item = &Value>| {
        let mut found = false;
        for set in sets {
            if !has_an_element(set) {
                return false;
            }
            found = found || has_two_elements(set);
        }
        found
    };
    match set {
        Value::Set(elements) => elements.len() >= 2,
        Value::IntSet(_) | Value::InfiniteSet(_) => true,
        Value::LazySet(lazy) => one_level(|| match lazy.as_ref() {
            LazySet::Sequences(elements) => has_an_element(elements),
            LazySet::Subsets(whole) => has_an_element(whole),
            LazySet::Functions(domain, codomain) => {
                has_an_element(domain) && has_two_elements(codomain)
            }
            LazySet::Product(sets) => one_has_two(&mut sets.iter()),
            LazySet::Records(fields) => one_has_two(&mut fields.values()),
            LazySet::Union(left, right) => has_two_elements(left) || has_two_elements(right),
            LazySet::Difference(..) => lazy.is_infinite(),
            LazySet::Filter(..)
            | LazySet::Image(..)
            | LazySet::Intersection(..)
            | LazySet::UnionOf(_) => false,
        }),
        _ => false,
    }
}

/// Whether the parts of `set` show that it has an element.
pub(crate) fn has_an_element(set: &Value) -> bool {
    match set {
        Value::Set(elements) => !elements.is_empty(),
        Value::IntSet(_) | Value::InfiniteSet(_) => true,
        Value::LazySet(lazy) => one_level(|| match lazy.as_ref() {
            LazySet::Sequences(_) | LazySet::Subsets(_) => true,
            LazySet::Functions(_, codomain) => has_an_element(codomain),
            LazySet::Product(sets) => sets.iter().all(has_an_element),
            LazySet::Records(fields) => fields.values().all(has_an_element),
            LazySet::Image(domain, _) => has_an_element(domain),
            LazySet::Union(left, right) => has_an_element(left) || has_an_element(right),
            LazySet::Difference(..) => lazy.is_infinite(),
            LazySet::Filter(..) | LazySet::Intersection(..) | LazySet::UnionOf(_) => false,
        }),
        _ => false,
    }
}

/// Whether `value` is certainly an infinite set.
pub fn is_infinite_set(value: &Value) -> bool {
    match value {
        Value::IntSet(_) | Value::InfiniteSet(_) => true,
        Value::LazySet(set) => one_level(|| set.is_infinite()),
        _ => false,
    }
}

/// The set without a list of elements that `value` is or is built from, as an
/// error names it.
pub fn unlisted_part(value: &Value) -> Option<String> {
    match value {
        Value::IntSet(_) | Value::InfiniteSet(_) => {
            Some(format!("the infinite set {}", format_value(value)))
        }
        Value::LazySet(set) => one_level(|| set.parts().into_iter().find_map(unlisted_part))
            .or_else(|| {
                let shown = format_value(value);
                Some(match set.is_infinite() {
                    true => format!("the infinite set {shown}"),
                    false => format!("the set {shown}, which is too large to enumerate"),
                })
            }),
        Value::LazyFn(function) => unlisted_part(&function.domain),
        _ => None,
    }
}

/// A lazy set or function that `value` is or holds at any depth.
pub fn lazy_part(value: &Value) -> Option<&Value> {
    if !ANY_BUILT.load(Relaxed) {
        return None;
    }
    match value {
        Value::LazySet(_) | Value::LazyFn(_) => Some(value),
        Value::Set(elements) => elements.iter().find_map(lazy_part),
        Value::Tuple(elements) => elements.iter().find_map(lazy_part),
        Value::Record(fields) => fields.values().find_map(lazy_part),
        Value::Fn(map) => map
            .iter()
            .find_map(|(key, value)| lazy_part(key).or_else(|| lazy_part(value))),
        Value::InfiniteSet(set) => set.others().iter().find_map(lazy_part),
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::IntSet(_) => None,
    }
}

/// How two values compare of which one is a lazy set or function: equal with the
/// same parts, and different when one is a set and the other is not, or one is
/// infinite and the other finite. Otherwise the order means nothing and the
/// comparison is noted as undecided.
pub(crate) fn compare_lazy(left: &Value, right: &Value) -> Ordering {
    let order = match (left, right) {
        (Value::LazySet(l), Value::LazySet(r)) => {
            if Arc::ptr_eq(l, r) || one_level(|| l == r) {
                return Ordering::Equal;
            }
            Arc::as_ptr(l).cmp(&Arc::as_ptr(r))
        }
        (Value::LazyFn(l), Value::LazyFn(r)) => {
            if Arc::ptr_eq(l, r) || one_level(|| l == r) {
                return Ordering::Equal;
            }
            Arc::as_ptr(l).cmp(&Arc::as_ptr(r))
        }
        _ => left.rank().cmp(&right.rank()),
    };
    if let Some(name) = undecided_between(left, right) {
        ANY_UNDECIDED.store(true, Relaxed);
        UNDECIDED.with(|undecided| {
            undecided.borrow_mut().get_or_insert(name);
        });
    }
    order
}

/// The infinite set because of which the parts of `left` and `right`, one of them
/// lazy, do not tell whether they are equal.
fn undecided_between(left: &Value, right: &Value) -> Option<String> {
    let is_set = |value: &Value| {
        matches!(
            value,
            Value::Set(_) | Value::IntSet(_) | Value::InfiniteSet(_) | Value::LazySet(_)
        )
    };
    let undecided = match (left, right) {
        (Value::LazySet(lazy), Value::Set(_)) | (Value::Set(_), Value::LazySet(lazy)) => {
            !lazy.is_infinite()
        }
        (Value::LazyFn(lazy), other) | (other, Value::LazyFn(lazy)) => match other {
            Value::Fn(_) | Value::Tuple(_) | Value::Record(_) => !is_infinite_set(&lazy.domain),
            other => matches!(other, Value::LazyFn(_)),
        },
        _ => is_set(left) && is_set(right),
    };
    undecided
        .then(|| unlisted_part(left).or_else(|| unlisted_part(right)))
        .flatten()
}

/// Whether a comparison was noted as undecided and not taken yet.
pub(crate) fn is_undecided_noted() -> bool {
    ANY_UNDECIDED.load(Relaxed) && UNDECIDED.with(|undecided| undecided.borrow().is_some())
}

/// The infinite set of the first comparison noted as undecided on this thread
/// since the last call.
pub(crate) fn take_undecided() -> Option<String> {
    if !ANY_UNDECIDED.load(Relaxed) {
        return None;
    }
    UNDECIDED.with(|undecided| undecided.borrow_mut().take())
}

/// Runs `compare`, whose comparisons decide nothing by themselves, without noting
/// the undecided ones.
pub(crate) fn without_noting<T>(compare: impl FnOnce() -> T) -> T {
    noted_by(compare).0
}

/// The result of `compare` and the infinite set of the first comparison it could
/// not decide, which is not noted.
pub(crate) fn noted_by<T>(compare: impl FnOnce() -> T) -> (T, Option<String>) {
    let before = take_undecided();
    let result = compare();
    let noted = take_undecided();
    if before.is_some() {
        UNDECIDED.with(|undecided| *undecided.borrow_mut() = before);
    }
    (result, noted)
}

impl std::fmt::Display for LazySet {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let part = |value: &Value| match value {
            Value::LazySet(set)
                if !matches!(
                    set.as_ref(),
                    LazySet::Filter(..) | LazySet::Image(..) | LazySet::Records(_)
                ) =>
            {
                format!("({})", format_value(value))
            }
            Value::InfiniteSet(_) => format!("({})", format_value(value)),
            _ => format_value(value),
        };
        let body = |closure: &Closure| crate::eval::format_expr_brief(&closure.body);
        match self {
            LazySet::Sequences(set) => write!(f, "Seq({})", format_value(set)),
            LazySet::Subsets(set) => write!(f, "SUBSET {}", part(set)),
            LazySet::Functions(domain, codomain) => {
                write!(
                    f,
                    "[{} -> {}]",
                    format_value(domain),
                    format_value(codomain)
                )
            }
            LazySet::Product(sets) => {
                let sets: Vec<String> = sets.iter().map(part).collect();
                f.write_str(&sets.join(" \\X "))
            }
            LazySet::Records(fields) => {
                let fields: Vec<String> = fields
                    .iter()
                    .map(|(name, set)| format!("{name} : {}", format_value(set)))
                    .collect();
                write!(f, "[{}]", fields.join(", "))
            }
            LazySet::Filter(domain, predicate) => {
                let var = &predicate.param;
                write!(f, "{{{var} \\in {} : {}}}", part(domain), body(predicate))
            }
            LazySet::Image(domain, element) => {
                let var = &element.param;
                write!(f, "{{{} : {var} \\in {}}}", body(element), part(domain))
            }
            LazySet::Union(left, right) => write!(f, "{} \\cup {}", part(left), part(right)),
            LazySet::Intersection(left, right) => {
                write!(f, "{} \\cap {}", part(left), part(right))
            }
            LazySet::Difference(left, right) => write!(f, "{} \\ {}", part(left), part(right)),
            LazySet::UnionOf(sets) => write!(f, "UNION {}", part(sets)),
        }
    }
}

impl std::fmt::Display for LazyFunction {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let function = format!(
            "[{} \\in {} |-> {}]",
            self.values.param,
            format_value(&self.domain),
            crate::eval::format_expr_brief(&self.values.body)
        );
        if self.updates.is_empty() {
            return f.write_str(&function);
        }
        let updates: Vec<String> = self
            .updates
            .iter()
            .map(|(key, value)| format!("![{}] = {}", format_value(key), format_value(value)))
            .collect();
        write!(f, "[{function} EXCEPT {}]", updates.join(", "))
    }
}
