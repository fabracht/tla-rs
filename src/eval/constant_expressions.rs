//! Values of constant expressions, kept for one model-checking run.
//!
//! TLC evaluates a definition that reads no state once and reuses its value. The
//! parser writes the body of a definition in place of its name, so here every
//! costly expression of the spec that evaluates to the same value again keeps
//! it, and a function definition `f[x \in S] == e` keeps its values at the
//! points applied so far.
//!
//! A value is reused only where the expression would evaluate to it again: every
//! name the evaluation reads from the environment, through the definitions it
//! uses, must have the value it had, for a collection the very one and not an equal
//! one, and every definition it uses must be the same. The value `@` stands for in an
//! `EXCEPT` is read under a name as well. An evaluation that fails is not kept, so it
//! fails again at each use, nor is one that compared sets held by their parts and could
//! not decide ([`crate::lazy_value`]).
//! When the names an expression reads change value, it is evaluated for the new ones and keeps
//! that value instead: one that reads a variable of the state is then evaluated once for each
//! value of it that follows another. One whose names change more often than its value is used,
//! as those of an expression that reads a bound variable do, looks for its value among a limited
//! number of recent ones, shared by all such expressions, as long as it often finds it there: the
//! next states have many of the values of this one, in another order ([`Recent`]).
//!
//! Expressions are identified by address. Those a run starts with are known:
//! the run borrows them, or ends when the resolved instances they are in are
//! replaced, so no other expression can take the address of one, and those the walker makes
//! and keeps for the run ([`super::expansions`]). A run keeps at most one value for each
//! costly expression, from the second evaluation on, so a set built once, to enumerate the
//! initial states say, is not kept at all. For the expressions of the spec, the number of
//! values is bounded by the size of the spec; the size of one is not, as with the constants
//! TLC keeps. The values of the expressions the walker makes, which can be many, one for each
//! call of an operator, have a limit together with what these read ([`MADE_MEMBERS`]), unless
//! the spec has the expression as well and evaluated it first; for the copies of a property that
//! is quantified over a set none are kept. A value is dropped when the
//! names it was found for change, so an expression evaluated for ever new values holds none. A
//! function keeps its values at a limited number of points of limited size ([`KeptFunction`]).

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::hash::{BuildHasherDefault, DefaultHasher, Hash, Hasher};
use std::marker::PhantomData;
use std::rc::Rc;
use std::sync::{Arc, Weak};

use super::Definitions;
use super::ast_utils::{definition, expr_references, names_of, visit_subexpressions};
use super::compare::{mismatch_is_false, value_contains};
use super::error::Result;
use super::expansions::{Expansions, Origin, forget_expansions};
use super::global_state::{RESOLVED_INSTANCES, with_state_vars_in_scope};
use super::recursive::KeptFunction;
use super::union_members::UnionMembers;
use crate::ast::{CommunityOperator, Env, Expr, OLD_VALUE, TlcExtOperator, Value};
use crate::lazy_value::is_undecided_noted;

/// How many points of a constant function are kept between two applications: a
/// function over an infinite domain can be applied to a new point in every state.
const KEPT_POINTS: usize = 4096;

/// How many members the values kept for expressions made for the run can have together, those
/// of their members included.
const MADE_MEMBERS: usize = 1 << 20;

/// How many values are kept together for the expressions whose names change more often than
/// one value is used, a power of two ([`Recent`]).
const RECENT_VALUES: usize = 1 << 16;

/// [`RECENT_VALUES`] while the `ASSUME`s are evaluated, each of which is evaluated once.
const RECENT_VALUES_OF_ASSUMES: usize = 1 << 10;

/// How many members such a value can have, with those of what it was found for.
const RECENT_MEMBERS: usize = 1 << 8;

/// How many members the values that take the place of others can have while the `ASSUME`s are
/// evaluated. Counting them takes time at each change, which a state that a recursive operator
/// passes on, made again at each step, would not get back.
const REPLACING_MEMBERS_OF_ASSUMES: usize = 1 << 8;

/// How many times such an expression is looked up before a quarter of them have to find a value.
const TRIED_LOOKUPS: u32 = 1 << 10;

/// How many parts the expressions and definitions that an expression of an `ASSUME` reaches can
/// have for each time it was evaluated, for what it reads to be worked out.
const PARTS_PER_EVALUATION: usize = 1 << 5;

/// How many elements the members of a `UNION` can have together for it to be built to test whether
/// it has a value.
const MOST_BUILT: usize = 1 << 20;

/// How many bytes of a string count as one member for that limit.
const MEMBER_BYTES: usize = 16;

/// How many of the collections that did not fit within that limit are remembered.
const REFUSED: usize = 4;

#[derive(Clone)]
enum Known {
    Value(Value),
    Function(Rc<KeptFunction>),
    Union(Rc<KeptUnion>),
}

/// A constant `UNION` that is not built: its members, and how many of them were tested for a
/// value so far.
struct KeptUnion {
    members: UnionMembers,
    tested: Cell<usize>,
}

/// What evaluating an expression reads: names, which the environment may bind,
/// and the definition behind each, if any. `in_run_definitions` once the definitions are
/// known to be those of the run itself, so they need no comparison there.
struct Reads {
    names: Vec<Arc<str>>,
    definitions: Vec<Option<Arc<Expr>>>,
    in_run_definitions: bool,
}

/// The values of [`Reads::names`] at an evaluation.
type ReadValues = Vec<Option<Value>>;

/// An expression that evaluates to the same value while its names have the values
/// `read`, and that value once it is kept. `users` counts the expressions that share it:
/// the value and what it was found for are dropped with the last one.
///
/// When a name has another value the expression is evaluated for that one and keeps the new
/// value, as one that reads a variable few actions change does well. `changes` counts those
/// times and `uses` the times a kept value was taken: one that is used less often than
/// it changes is given up ([`Constant::is_worth_keeping`]).
struct Constant {
    written: Fingerprint,
    reads: Reads,
    read: ReadValues,
    known: Option<Known>,
    users: usize,
    changes: u64,
    uses: u64,
    /// How many times its value was looked for among the recent ones, and found there.
    lookups: u32,
    found: u32,
    /// Whether expressions look for its value there.
    is_recent: bool,
    /// Whether only expressions made for the run share it: what such constants keep has a
    /// limit, as the run can make many expressions.
    is_made: bool,
}

/// A collection that expressions made for the run read or keep: how many times, and what it
/// counts for their limit, once however many hold it.
struct Held {
    times: usize,
    members: usize,
}

/// How many times the names of an expression can have other values before its value has to
/// be used more often than they do.
const TRIED_CHANGES: u64 = 32;

impl Constant {
    fn is_worth_keeping(&self) -> bool {
        self.changes < TRIED_CHANGES || self.uses > self.changes
    }
}

#[derive(Clone, Copy)]
enum Entry {
    /// An expression of an `ASSUME` or of what one uses, by how often it was evaluated. Most are
    /// evaluated once, and working out what one reads takes time in proportion to what it
    /// reaches, so that waits until it was evaluated often enough ([`PARTS_PER_EVALUATION`]).
    Unseen {
        evaluations: usize,
    },
    Unvisited {
        is_made: bool,
    },
    Varies,
    Constant(usize),
    /// A constant given up, which looks for its value among the [`Recent`] ones.
    Recent(usize),
}

/// The value that the constant `index` had when its names had the values `read`.
struct Recent {
    index: usize,
    read: ReadValues,
    value: Value,
}

/// Hashes an address by multiplying it, which spreads its bits enough: every
/// costly expression looks itself up at each evaluation.
#[derive(Default)]
pub(super) struct AddressHasher(u64);

impl Hasher for AddressHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.write_u64(u64::from(*byte));
        }
    }

    fn write_u64(&mut self, value: u64) {
        let product = (self.0 ^ value).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        self.0 = product ^ (product >> 32);
    }

    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }
}

/// The expressions of a run by address, and its constants, each shared by the
/// expressions written alike that read the same: the copies of a definition's
/// body. `alike` finds the constants of an expression by its [`Fingerprint`], and
/// `kept` lists those that kept a value in the order they did.
struct Run {
    run_definitions: usize,
    entries: HashMap<usize, Entry, BuildHasherDefault<AddressHasher>>,
    constants: Vec<Constant>,
    alike: HashMap<Fingerprint, Vec<usize>>,
    kept: Vec<usize>,
    recent: Vec<Option<Recent>>,
    /// How many recent values there can be, a power of two.
    recent_values: usize,
    /// How many members the values that take the place of others can have.
    replacing_members: usize,
    /// What the constants made for the run hold, by address, and its members together.
    held: HashMap<usize, Held, BuildHasherDefault<AddressHasher>>,
    made_members: usize,
    /// The last collections there was no room for, each with the room there was, so that the
    /// expressions that read one do not count its members again. They are not kept alive, only
    /// their addresses, which no other collection can have meanwhile.
    refused: VecDeque<(Weak<dyn Any>, usize)>,
}

thread_local! {
    static RUN: RefCell<Option<Run>> = const { RefCell::new(None) };
}

/// Keeps the values of a run's constant expressions until dropped, then restores
/// those of an enclosing run.
pub(crate) struct ConstantExpressions<'a> {
    enclosing: Option<Run>,
    expansions: Option<Expansions>,
    expressions: PhantomData<&'a Expr>,
}

impl Drop for ConstantExpressions<'_> {
    fn drop(&mut self) {
        let enclosing = self.enclosing.take();
        RUN.with(|run| *run.borrow_mut() = enclosing);
        self.expansions = None;
    }
}

/// Stands for how an expression is written, in 128 bits: a copy of each costly
/// expression would take, for nested ones, memory quadratic in their depth.
type Fingerprint = (u64, u64);

/// Two hashes in one pass, the second of the same bytes after a prefix.
struct Fingerprinter(DefaultHasher, DefaultHasher);

impl Hasher for Fingerprinter {
    fn finish(&self) -> u64 {
        self.0.finish()
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.write(bytes);
        self.1.write(bytes);
    }
}

/// The fingerprint of `expr`. A collection written into it as a value, as a constant
/// of the cfg may be, counts as itself, not as those equal to it ([`is_known_same`]);
/// the expressions of a run hold theirs, so no other one has its address.
fn fingerprint(expr: &Expr) -> Fingerprint {
    let mut hashers = Fingerprinter(DefaultHasher::new(), DefaultHasher::new());
    hashers.1.write_u8(1);
    expr.hash(&mut hashers);
    let hashers = RefCell::new(hashers);
    visit_subexpressions(expr, &|e| {
        if let Expr::Lit(value) = e
            && let Some(address) = collection_address(value)
        {
            address.hash(&mut *hashers.borrow_mut());
        }
        false
    });
    let hashers = hashers.into_inner();
    (hashers.0.finish(), hashers.1.finish())
}

pub(super) fn address(expr: &Expr) -> usize {
    std::ptr::from_ref(expr) as usize
}

/// Starts a run over `expressions`, `defs` and the resolved instances, whose
/// constant expressions keep their values while the returned scope lives.
pub(crate) fn keep_constant_expressions<'a>(
    expressions: impl IntoIterator<Item = &'a Expr>,
    defs: &'a Definitions,
) -> ConstantExpressions<'a> {
    let unvisited = Entry::Unvisited { is_made: false };
    keep_from(unvisited, RECENT_VALUES, MADE_MEMBERS, expressions, defs)
}

/// [`keep_constant_expressions`] while `assumes` are evaluated. What is kept has the limit of
/// the expressions made for a run, since each `ASSUME` is evaluated once and its values are of no
/// use after it.
pub(crate) fn keep_while_assuming<'a>(
    assumes: &'a [Expr],
    defs: &'a Definitions,
) -> ConstantExpressions<'a> {
    let unseen = Entry::Unseen { evaluations: 0 };
    keep_from(
        unseen,
        RECENT_VALUES_OF_ASSUMES,
        REPLACING_MEMBERS_OF_ASSUMES,
        assumes,
        defs,
    )
}

fn keep_from<'a>(
    first: Entry,
    recent_values: usize,
    replacing_members: usize,
    expressions: impl IntoIterator<Item = &'a Expr>,
    defs: &'a Definitions,
) -> ConstantExpressions<'a> {
    let entries = RefCell::new(HashMap::default());
    let nodes = RefCell::new(HashMap::default());
    let register = |expr: &Expr| {
        visit_subexpressions(expr, &|e| {
            nodes.borrow_mut().insert(address(e), Origin::Written);
            if keeps_its_value(e) {
                entries.borrow_mut().insert(address(e), first);
            }
            false
        });
    };
    expressions.into_iter().for_each(register);
    RESOLVED_INSTANCES.with(|instances| {
        std::iter::once(defs)
            .chain(instances.borrow().values())
            .flat_map(Definitions::values)
            .for_each(|(_, body)| register(body))
    });
    let run = Run {
        run_definitions: std::ptr::from_ref(defs) as usize,
        entries: entries.into_inner(),
        constants: Vec::new(),
        alike: HashMap::new(),
        kept: Vec::new(),
        recent: Vec::new(),
        recent_values,
        replacing_members,
        held: HashMap::default(),
        made_members: 0,
        refused: VecDeque::new(),
    };
    ConstantExpressions {
        enclosing: RUN.with(|current| current.borrow_mut().replace(run)),
        expansions: Some(Expansions::start(nodes.into_inner(), defs)),
        expressions: PhantomData,
    }
}

/// Ends the run in progress, whose expressions are no longer known to live.
pub(super) fn forget_constant_expressions() {
    RUN.with(|run| *run.borrow_mut() = None);
    forget_expansions();
}

/// Adds `expressions`, kept for the run in progress until it ends, to those whose values it
/// keeps, each with where it comes from.
pub(crate) fn know_expressions<'a>(expressions: impl IntoIterator<Item = (&'a Expr, Origin)>) {
    RUN.with(|run| {
        let mut run = run.borrow_mut();
        let Some(run) = run.as_mut() else { return };
        let entries = RefCell::new(&mut run.entries);
        for (expr, origin) in expressions {
            let is_made = origin != Origin::Written;
            visit_subexpressions(expr, &|e| {
                if keeps_its_value(e) {
                    let unvisited = Entry::Unvisited { is_made };
                    entries.borrow_mut().insert(address(e), unvisited);
                }
                false
            });
        }
    });
}

/// Whether evaluating an expression of this kind can cost much more than looking
/// up its value.
pub(super) fn is_costly(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::SetFilter(..)
            | Expr::SetMap(..)
            | Expr::BigUnion(_)
            | Expr::Powerset(_)
            | Expr::FunctionSet(..)
            | Expr::RecordSet(_)
            | Expr::Cartesian(_)
            | Expr::Union(..)
            | Expr::Intersect(..)
            | Expr::SetMinus(..)
            | Expr::Permutations(_)
            | Expr::TransitiveClosure(_)
            | Expr::ReflexiveTransitiveClosure(_)
            | Expr::Choose(..)
            | Expr::Forall(..)
            | Expr::Exists(..)
            | Expr::FnDef(..)
            | Expr::FnCall(..)
            | Expr::CustomOp(..)
            | Expr::RandomConstant(..)
    )
}

/// Whether an expression of this kind keeps its value: a costly one, and a set written as a
/// range or by several elements, which is built again at each use.
pub(super) fn keeps_its_value(expr: &Expr) -> bool {
    match expr {
        Expr::SetRange(..) => true,
        Expr::SetEnum(elements) => elements.len() > 1,
        _ => is_costly(expr),
    }
}

enum Lookup {
    /// The value the expression evaluates to here.
    Known(Known),
    /// The expression kept no value yet, and evaluates to one to keep. Its names have had
    /// other values `changes` times: when a recursive operator evaluates it for more of them
    /// meanwhile, its value is no longer that of the ones it is found for.
    Keep { changes: u64 },
    /// The value the constant at `index` evaluates to belongs at `place` among the recent ones.
    KeepRecent { index: usize, place: usize },
    /// The expression is evaluated without keeping its value.
    Evaluate,
}

impl Run {
    fn lookup(&mut self, expr: &Expr, env: &Env, defs: &Definitions) -> Lookup {
        let index = match self.entries.get(&address(expr)) {
            None | Some(Entry::Varies) => return Lookup::Evaluate,
            Some(&Entry::Unseen { evaluations }) => {
                let evaluations = evaluations + 1;
                let next = match evaluations.is_power_of_two()
                    && evaluations > 1
                    && reaches_at_most(evaluations * PARTS_PER_EVALUATION, expr, defs)
                {
                    true => Entry::Unvisited { is_made: true },
                    false => Entry::Unseen { evaluations },
                };
                self.entries.insert(address(expr), next);
                match next {
                    Entry::Unseen { .. } => return Lookup::Evaluate,
                    _ => return self.lookup(expr, env, defs),
                }
            }
            Some(Entry::Constant(index)) => *index,
            Some(&Entry::Recent(index)) => return self.lookup_recent(expr, index, env, defs),
            Some(&Entry::Unvisited { is_made }) => match self.visit(expr, is_made, env, defs) {
                Some(index) => index,
                None => return Lookup::Evaluate,
            },
        };
        let in_run_definitions = std::ptr::from_ref(defs) as usize == self.run_definitions;
        let constant = &mut self.constants[index];
        if !constant.reads.resolve_alike(defs, in_run_definitions) {
            return Lookup::Evaluate;
        }
        if !constant.reads.are_unchanged(&constant.read, env) {
            self.constants[index].changes += 1;
            let changes = self.constants[index].changes;
            if self.constants[index].is_worth_keeping() && self.read_again(index, env) {
                return Lookup::Keep { changes };
            }
            self.leave(expr, index);
            let constant = &self.constants[index];
            let alike = self.recent_alike(constant.written, &constant.reads);
            let recent = alike.unwrap_or(index);
            self.constants[recent].is_recent = true;
            self.entries.insert(address(expr), Entry::Recent(recent));
            return Lookup::Evaluate;
        }
        constant.uses += u64::from(constant.known.is_some());
        let changes = constant.changes;
        let known = constant.known.clone();
        known.map_or(Lookup::Keep { changes }, Lookup::Known)
    }

    /// The constant with values among the recent ones for the expressions that are `written`
    /// alike and have the same `reads`.
    fn recent_alike(&self, written: Fingerprint, reads: &Reads) -> Option<usize> {
        self.alike.get(&written)?.iter().copied().find(|&index| {
            let constant = &self.constants[index];
            constant.is_recent && constant.reads.are_those_of(reads)
        })
    }

    /// The value of the constant at `index` among the recent ones.
    fn lookup_recent(
        &mut self,
        expr: &Expr,
        index: usize,
        env: &Env,
        defs: &Definitions,
    ) -> Lookup {
        let in_run_definitions = std::ptr::from_ref(defs) as usize == self.run_definitions;
        let constant = &mut self.constants[index];
        if !constant.reads.resolve_alike(defs, in_run_definitions) {
            return Lookup::Evaluate;
        }
        constant.lookups += 1;
        let place = constant.reads.place(index, env) & (self.recent_values - 1);
        if let Some(Some(recent)) = self.recent.get(place)
            && recent.index == index
            && constant.reads.are_unchanged(&recent.read, env)
        {
            constant.found += 1;
            return Lookup::Known(Known::Value(recent.value.clone()));
        }
        if constant.lookups >= TRIED_LOOKUPS {
            let is_worth_looking = constant.found >= constant.lookups / 4;
            constant.lookups = 0;
            constant.found = 0;
            if !is_worth_looking {
                self.entries.insert(address(expr), Entry::Varies);
                return Lookup::Evaluate;
            }
        }
        Lookup::KeepRecent { index, place }
    }

    /// Keeps `value` for the values that the names of the constant at `index` have in `env`,
    /// at `place` among the recent ones.
    fn keep_recent(&mut self, index: usize, place: usize, value: &Value, env: &Env) {
        let read = self.constants[index].reads.values(env);
        let members = read.iter().flatten().chain([value]);
        if members_with(0, members, RECENT_MEMBERS).is_none() {
            return;
        }
        if self.recent.is_empty() {
            self.recent.resize_with(self.recent_values, || None);
        }
        self.recent[place] = Some(Recent {
            index,
            read,
            value: value.clone(),
        });
    }

    /// The constant that `expr`, evaluated for the first time, shares with an
    /// expression evaluated before, or `None` when there is none.
    fn visit(
        &mut self,
        expr: &Expr,
        is_made: bool,
        env: &Env,
        defs: &Definitions,
    ) -> Option<usize> {
        let Some(reads) = Reads::of(expr, defs) else {
            self.entries.insert(address(expr), Entry::Varies);
            return None;
        };
        let written = fingerprint(expr);
        let constants = &self.constants;
        let shared = self.alike.get(&written).and_then(|alike| {
            alike.iter().copied().find(|&index| {
                let constant = &constants[index];
                constant.users > 0
                    && constant.reads.are_those_of(&reads)
                    && reads.are_unchanged(&constant.read, env)
            })
        });
        if shared.is_none()
            && let Some(recent) = self.recent_alike(written, &reads)
        {
            self.entries.insert(address(expr), Entry::Recent(recent));
            return None;
        }
        let index = shared.unwrap_or(self.constants.len());
        if shared.is_none() {
            let read = reads.values(env);
            if is_made && !self.hold_within_limit(read.iter().flatten()) {
                self.entries.insert(address(expr), Entry::Varies);
                return None;
            }
            self.constants.push(Constant {
                written,
                read,
                reads,
                known: None,
                users: 0,
                changes: 0,
                uses: 0,
                lookups: 0,
                found: 0,
                is_recent: false,
                is_made,
            });
            self.alike.entry(written).or_default().push(index);
        }
        self.entries.insert(address(expr), Entry::Constant(index));
        let constant = &mut self.constants[index];
        constant.users += 1;
        if !is_made && constant.is_made {
            let (read, known) = (constant.read.clone(), constant.known.clone());
            self.release(read.iter().flatten());
            self.release_known(known.as_ref());
            self.constants[index].is_made = false;
        }
        shared
    }

    /// Takes the values that the names of the constant at `index` have in `env` for those it is
    /// found for, and drops its value; whether there was room for them.
    fn read_again(&mut self, index: usize, env: &Env) -> bool {
        self.forget(index);
        let constant = &mut self.constants[index];
        let read = constant.reads.values(env);
        if constant.is_made {
            let replaced = std::mem::take(&mut constant.read);
            let is_held = |value: &&Value| {
                held_address(value).is_some_and(|address| self.held.contains_key(&address))
            };
            let (held, others): (Vec<&Value>, Vec<&Value>) =
                read.iter().flatten().partition(is_held);
            if !self.can_replace(others.iter().copied()) {
                self.constants[index].read = replaced;
                return false;
            }
            held.iter().for_each(|value| self.hold(value));
            self.release(replaced.iter().flatten());
            if !self.hold_within_limit(others.into_iter()) {
                replaced.iter().flatten().for_each(|value| self.hold(value));
                self.release(held.into_iter());
                self.constants[index].read = replaced;
                return false;
            }
        }
        self.constants[index].read = read;
        true
    }

    /// Whether `values` are small enough to take the place of others.
    fn can_replace<'v>(&self, values: impl Iterator<Item = &'v Value>) -> bool {
        self.replacing_members >= MADE_MEMBERS
            || members_with(0, values, self.replacing_members).is_some()
    }

    /// Counts `values` for the limit of the expressions made for the run; when that is more than
    /// there is room for, they are not counted and the answer is no.
    fn hold_within_limit<'v>(&mut self, values: impl Iterator<Item = &'v Value> + Clone) -> bool {
        values.clone().for_each(|value| self.hold(value));
        let is_within = self.made_members <= MADE_MEMBERS;
        if !is_within {
            self.release(values);
        }
        is_within
    }

    fn hold(&mut self, value: &Value) {
        let Some(address) = held_address(value) else {
            return;
        };
        if let Some(held) = self.held.get_mut(&address) {
            held.times += 1;
            return;
        }
        let parts = lazy_parts(value);
        let left = MADE_MEMBERS.saturating_sub(self.made_members);
        let members = match &parts {
            Some(parts) => 1 + parts.len(),
            None => self.members_that_fit(value, left).unwrap_or(left + 1),
        };
        self.held.insert(address, Held { times: 1, members });
        self.made_members += members;
        crate::lazy_value::one_level(|| {
            for part in parts.into_iter().flatten() {
                self.hold(part);
            }
        });
    }

    /// [`members_within`] of the collection `value`, without counting again what was refused.
    fn members_that_fit(&mut self, value: &Value, left: usize) -> Option<usize> {
        let address = collection_address(value);
        let mut refused = self.refused.iter();
        if refused.any(|(known, room)| left <= *room && address == Some(weak_address(known))) {
            return None;
        }
        #[cfg(test)]
        tests::count_a_counting();
        let members = members_within(value, left);
        if members.is_none()
            && left > 0
            && let Some(collection) = weak_collection(value)
        {
            self.refused.truncate(REFUSED - 1);
            self.refused.push_front((collection, left));
        }
        members
    }

    fn release<'v>(&mut self, values: impl Iterator<Item = &'v Value>) {
        for value in values {
            let Some(address) = held_address(value) else {
                continue;
            };
            let Some(held) = self.held.get_mut(&address) else {
                continue;
            };
            held.times -= 1;
            if held.times == 0 {
                self.made_members -= held.members;
                self.held.remove(&address);
                crate::lazy_value::one_level(|| {
                    self.release(lazy_parts(value).into_iter().flatten());
                });
            }
        }
    }

    fn release_known(&mut self, known: Option<&Known>) {
        match known {
            Some(Known::Value(value)) => self.release(std::iter::once(value)),
            Some(Known::Function(_)) => self.made_members -= KEPT_POINTS,
            Some(Known::Union(union)) => self.release(union.members.sets().iter()),
            None => {}
        }
    }

    /// Ends the part of `expr` in the constant at `index`: it is evaluated each time from now on.
    fn leave(&mut self, expr: &Expr, index: usize) {
        self.entries.insert(address(expr), Entry::Varies);
        let constant = &mut self.constants[index];
        constant.users -= 1;
        if constant.users == 0 {
            let read = std::mem::take(&mut constant.read);
            if constant.is_made {
                self.release(read.iter().flatten());
            }
            self.forget(index);
        }
    }

    /// Keeps `known` for `expr`, looked up after `changes` ([`Lookup::Keep`]). A value takes
    /// the place of those its subexpressions kept while it was evaluated, all but the first
    /// `kept_before`: it is not evaluated again, so they are not needed.
    fn keep(&mut self, expr: &Expr, known: Known, changes: u64, kept_before: usize) {
        let Some(&Entry::Constant(index)) = self.entries.get(&address(expr)) else {
            return;
        };
        if self.constants[index].changes != changes {
            return;
        }
        if matches!(known, Known::Value(_)) {
            for inner in self.kept.split_off(kept_before.min(self.kept.len())) {
                self.forget(inner);
            }
        }
        self.forget(index);
        if self.constants[index].is_made {
            let has_room = match &known {
                Known::Value(value) => {
                    let is_held =
                        held_address(value).is_some_and(|address| self.held.contains_key(&address));
                    (changes == 0 || is_held || self.can_replace(std::iter::once(value)))
                        && self.hold_within_limit(std::iter::once(value))
                }
                Known::Function(_) => {
                    let has_room = self.made_members + KEPT_POINTS <= MADE_MEMBERS;
                    self.made_members += if has_room { KEPT_POINTS } else { 0 };
                    has_room
                }
                Known::Union(union) => self.hold_within_limit(union.members.sets().iter()),
            };
            if !has_room {
                self.leave(expr, index);
                return;
            }
        }
        self.constants[index].known = Some(known);
        if self.constants[index].changes == 0 {
            self.kept.push(index);
        }
    }

    fn forget(&mut self, index: usize) {
        let constant = &mut self.constants[index];
        let known = constant.known.take();
        if constant.is_made {
            self.release_known(known.as_ref());
        }
    }
}

/// The values that a set or function held by its parts holds.
fn lazy_parts(value: &Value) -> Option<Vec<&Value>> {
    match value {
        Value::LazySet(set) => Some(set.held()),
        Value::LazyFn(function) => Some(function.held()),
        _ => None,
    }
}

/// How many members `value` has, with those of its members and itself, or `None` when they
/// are more than `limit`. A string has one for each [`MEMBER_BYTES`] of it.
fn members_within(value: &Value, limit: usize) -> Option<usize> {
    let itself = (limit > 0).then_some(1);
    match value {
        Value::Bool(_) | Value::Int(_) | Value::Model(_) | Value::IntSet(_) => itself,
        Value::Str(string) => {
            Some(1 + string.len() / MEMBER_BYTES).filter(|members| *members <= limit)
        }
        Value::InfiniteSet(set) => members_with(1 + set.listed(), set.others().iter(), limit),
        Value::Set(set) => members_with(1, set.iter(), limit),
        Value::Tuple(tuple) => members_with(1, tuple.iter(), limit),
        Value::Record(record) => members_with(1, record.values(), limit),
        Value::Fn(function) => {
            let entries = function.iter().flat_map(|(key, value)| [key, value]);
            members_with(1, entries, limit)
        }
        Value::LazySet(_) | Value::LazyFn(_) => {
            members_with(1, lazy_parts(value).into_iter().flatten(), limit)
        }
    }
}

/// `own` members and those of `values`, as [`members_within`] counts them.
pub(crate) fn members_with<'v>(
    own: usize,
    mut values: impl Iterator<Item = &'v Value>,
    limit: usize,
) -> Option<usize> {
    let left = limit.checked_sub(own)?;
    let of_values = crate::lazy_value::one_level(|| {
        values.try_fold(0, |size, value| {
            Some(size + members_within(value, left - size)?)
        })
    })?;
    Some(own + of_values)
}

fn lookup(expr: &Expr, env: &Env, defs: &Definitions) -> Lookup {
    RUN.with(|run| match run.borrow_mut().as_mut() {
        Some(run) => run.lookup(expr, env, defs),
        None => Lookup::Evaluate,
    })
}

/// How many times the names of the constant that `expr` stands for have had other values.
fn changes_of(expr: &Expr) -> u64 {
    RUN.with(|run| {
        let run = run.borrow();
        let changes = run
            .as_ref()
            .and_then(|run| match run.entries.get(&address(expr)) {
                Some(&Entry::Constant(index)) => Some(run.constants[index].changes),
                _ => None,
            });
        changes.unwrap_or_default()
    })
}

fn kept_so_far() -> usize {
    RUN.with(|run| run.borrow().as_ref().map_or(0, |run| run.kept.len()))
}

fn keep(expr: &Expr, value: Known, changes: u64, kept_before: usize) {
    RUN.with(|run| {
        if let Some(run) = run.borrow_mut().as_mut() {
            run.keep(expr, value, changes, kept_before);
        }
    });
}

/// The value of the costly `expr`: the one it kept when it would evaluate to it
/// again, that of `evaluate` otherwise.
pub(super) fn constant_value(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
    evaluate: impl FnOnce(&mut Env) -> Result<Value>,
) -> Result<Value> {
    let found = match lookup(expr, env, defs) {
        Lookup::Known(Known::Function(_)) if matches!(expr, Expr::SetFilter(..)) => Lookup::Keep {
            changes: changes_of(expr),
        },
        Lookup::Known(Known::Union(union)) => {
            let value = union.members.built()?;
            keep_built(expr, &value);
            return Ok(value);
        }
        found => found,
    };
    match found {
        Lookup::Known(Known::Value(value)) => Ok(value),
        Lookup::Keep { changes } if !mismatch_is_false() => {
            let kept_before = kept_so_far();
            let value = evaluate(env)?;
            if !is_undecided_noted() {
                keep(expr, Known::Value(value.clone()), changes, kept_before);
            }
            Ok(value)
        }
        Lookup::KeepRecent { index, place } if !mismatch_is_false() => {
            let value = evaluate(env)?;
            if !is_undecided_noted() {
                RUN.with(|run| {
                    if let Some(run) = run.borrow_mut().as_mut() {
                        run.keep_recent(index, place, &value, env);
                    }
                });
            }
            Ok(value)
        }
        _ => evaluate(env),
    }
}

/// Whether `element` is in the set `filter`, when what is kept of it tells.
pub(super) fn known_in_filter(
    filter: &Expr,
    element: &Value,
    env: &Env,
    defs: &Definitions,
) -> Option<Result<bool>> {
    if mismatch_is_false() {
        return None;
    }
    match lookup(filter, env, defs) {
        Lookup::Known(Known::Value(set)) => Some(value_contains(&set, element)),
        Lookup::Known(Known::Function(answers)) => match answers.known_at(element) {
            Some(Value::Bool(answer)) => Some(Ok(answer)),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `element` is in the set `filter`, of which `holds` tests that one element.
/// The answers for a constant filter are kept as the values of a function are, so that
/// its predicate is evaluated once for each element it is asked for, and at no other.
pub(super) fn in_constant_filter(
    filter: &Expr,
    element: &Value,
    env: &mut Env,
    defs: &Definitions,
    holds: impl FnOnce(&mut Env) -> Result<bool>,
) -> Result<bool> {
    if mismatch_is_false() {
        return holds(env);
    }
    let answers = match lookup(filter, env, defs) {
        Lookup::Known(Known::Value(set)) => return value_contains(&set, element),
        Lookup::Known(Known::Function(answers)) => answers,
        Lookup::Keep { changes } => {
            let answers = Rc::<KeptFunction>::default();
            keep(
                filter,
                Known::Function(answers.clone()),
                changes,
                kept_so_far(),
            );
            answers
        }
        Lookup::Known(Known::Union(_)) | Lookup::KeepRecent { .. } | Lookup::Evaluate => {
            return holds(env);
        }
    };
    if let Some(Value::Bool(answer)) = answers.known_at(element) {
        return Ok(answer);
    }
    answers.keep_at_most(KEPT_POINTS);
    let answer = holds(env)?;
    if !is_undecided_noted() {
        answers.keep_at(element, &Value::Bool(answer));
    }
    Ok(answer)
}

/// Keeps `value` for the `UNION` `union`, of which the members were kept.
fn keep_built(union: &Expr, value: &Value) {
    if !mismatch_is_false() && !is_undecided_noted() {
        let value = Known::Value(value.clone());
        keep(union, value, changes_of(union), kept_so_far());
    }
}

/// Whether `element` is in the `UNION` `union`, of which `evaluate` gives the members. They are
/// kept for a constant one, which is built once as many of them were tested as it can have
/// elements, so that it takes at most about twice the work of the better of both ways.
pub(super) fn in_constant_union(
    union: &Expr,
    element: &Value,
    env: &mut Env,
    defs: &Definitions,
    evaluate: impl FnOnce(&mut Env) -> Result<UnionMembers>,
) -> Result<bool> {
    if mismatch_is_false() {
        return evaluate(env)?.contain(element);
    }
    let kept = match lookup(union, env, defs) {
        Lookup::Known(Known::Value(built)) => return value_contains(&built, element),
        Lookup::Known(Known::Union(kept)) => kept,
        Lookup::Keep { changes } => {
            let kept_before = kept_so_far();
            let members = evaluate(env)?;
            if is_undecided_noted() {
                return members.contain(element);
            }
            let kept = Rc::new(KeptUnion {
                members,
                tested: Cell::new(0),
            });
            keep(union, Known::Union(kept.clone()), changes, kept_before);
            kept
        }
        Lookup::KeepRecent { index, place } => {
            let members = evaluate(env)?;
            if is_undecided_noted() || members.size().is_none_or(|size| size > RECENT_MEMBERS) {
                return members.contain(element);
            }
            let built = members.built()?;
            RUN.with(|run| {
                if let Some(run) = run.borrow_mut().as_mut() {
                    run.keep_recent(index, place, &built, env);
                }
            });
            return value_contains(&built, element);
        }
        Lookup::Known(Known::Function(_)) | Lookup::Evaluate => {
            return evaluate(env)?.contain(element);
        }
    };
    let tested = kept.tested.get() + kept.members.sets().len();
    kept.tested.set(tested);
    let is_worth_building = |size| size <= MOST_BUILT && size <= tested;
    if !kept.members.size().is_some_and(is_worth_building) {
        return kept.members.contain(element);
    }
    let built = kept.members.built()?;
    keep_built(union, &built);
    value_contains(&built, element)
}

/// `apply` run with what is kept of the function the definition `expr` stands for:
/// what was found before when it would evaluate to it again, nothing yet otherwise.
pub(super) fn with_constant_function(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
    apply: impl FnOnce(Rc<KeptFunction>, &mut Env) -> Result<Value>,
) -> Result<Value> {
    if mismatch_is_false() {
        return apply(Rc::default(), env);
    }
    let function = match lookup(expr, env, defs) {
        Lookup::Known(Known::Function(function)) => {
            function.keep_at_most(KEPT_POINTS);
            function
        }
        Lookup::Keep { changes } => {
            let function = Rc::<KeptFunction>::default();
            keep(
                expr,
                Known::Function(function.clone()),
                changes,
                kept_so_far(),
            );
            function
        }
        _ => return apply(Rc::default(), env),
    };
    apply(function, env)
}

impl Reads {
    /// What evaluating `expr` in `defs` reads, the state variables among them, or `None` when
    /// it reads anything that is no name, such as a primed variable, or has an effect.
    fn of(expr: &Expr, defs: &Definitions) -> Option<Self> {
        let mut names = names_read(expr, &[])?;
        let mut pending: Vec<Arc<str>> = names.iter().cloned().collect();
        while let Some(name) = pending.pop() {
            let Some(found) = definition(defs, &name) else {
                continue;
            };
            let (params, body) = found.as_ref();
            for read in names_read(body, params)? {
                if names.insert(read.clone()) {
                    pending.push(read);
                }
            }
        }
        let names: Vec<Arc<str>> = names.into_iter().collect();
        Some(Reads {
            definitions: names
                .iter()
                .map(|name| defs.get(name).map(|(_, body)| body.clone()))
                .collect(),
            names,
            in_run_definitions: false,
        })
    }

    /// Whether these are the names and definitions of `other`.
    fn are_those_of(&self, other: &Reads) -> bool {
        self.names == other.names
            && self
                .definitions
                .iter()
                .zip(&other.definitions)
                .all(|(body, other)| is_same_definition(body.as_ref(), other.as_ref()))
    }

    fn values(&self, env: &Env) -> ReadValues {
        self.names
            .iter()
            .map(|name| env.get(name).cloned())
            .collect()
    }

    fn are_unchanged(&self, read: &ReadValues, env: &Env) -> bool {
        self.names
            .iter()
            .zip(read)
            .all(|(name, value)| match (env.get(name), value) {
                (Some(now), Some(then)) => is_known_same(now, then),
                (now, then) => now.is_none() && then.is_none(),
            })
    }

    /// The hash that tells where the value that the constant `index` has in `env` is among the
    /// recent ones.
    fn place(&self, index: usize, env: &Env) -> usize {
        let mut hasher = AddressHasher::default();
        hasher.write_usize(index);
        for value in self.names.iter().filter_map(|name| env.get(name)) {
            match (collection_address(value), value) {
                (Some(address), _) => hasher.write_usize(address),
                (None, Value::Str(text) | Value::Model(text)) => {
                    text.len().hash(&mut hasher);
                    let (words, rest) = text.as_bytes().as_chunks::<8>();
                    (words.iter()).for_each(|word| hasher.write_u64(u64::from_le_bytes(*word)));
                    hasher.write(rest);
                }
                (None, _) => value.hash(&mut hasher),
            }
        }
        hasher.finish() as usize
    }

    /// Whether each name read has the definition in `defs` that it had, or none as
    /// before; compared once for the definitions of the run itself.
    fn resolve_alike(&mut self, defs: &Definitions, in_run_definitions: bool) -> bool {
        if in_run_definitions && self.in_run_definitions {
            return true;
        }
        let alike = self
            .names
            .iter()
            .zip(&self.definitions)
            .all(|(name, body)| {
                is_same_definition(body.as_ref(), defs.get(name).map(|(_, found)| found))
            });
        self.in_run_definitions |= alike && in_run_definitions;
        alike
    }
}

/// Whether `left` and `right` are one value, found without comparing collections: two
/// scalars that are equal, or two uses of one collection. Comparing collections by their
/// members would take time in proportion to their size at every use, and those held by
/// their parts cannot always be compared.
pub(crate) fn is_known_same(left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Value::Set(left), Value::Set(right)) => Arc::ptr_eq(left, right),
        (Value::Fn(left), Value::Fn(right)) => Arc::ptr_eq(left, right),
        (Value::Record(left), Value::Record(right)) => Arc::ptr_eq(left, right),
        (Value::Tuple(left), Value::Tuple(right)) => Arc::ptr_eq(left, right),
        (Value::InfiniteSet(left), Value::InfiniteSet(right)) => Arc::ptr_eq(left, right),
        (Value::LazySet(left), Value::LazySet(right)) => Arc::ptr_eq(left, right),
        (Value::LazyFn(left), Value::LazyFn(right)) => Arc::ptr_eq(left, right),
        (Value::Bool(left), Value::Bool(right)) => left == right,
        (Value::Int(left), Value::Int(right)) => left == right,
        (Value::Str(left), Value::Str(right)) | (Value::Model(left), Value::Model(right)) => {
            left == right
        }
        (Value::IntSet(left), Value::IntSet(right)) => left == right,
        _ => false,
    }
}

/// The address of a collection, `None` for a scalar.
pub(crate) fn collection_address(value: &Value) -> Option<usize> {
    match value {
        Value::Set(set) => Some(Arc::as_ptr(set) as usize),
        Value::Fn(function) => Some(Arc::as_ptr(function) as usize),
        Value::Record(record) => Some(Arc::as_ptr(record) as usize),
        Value::Tuple(tuple) => Some(Arc::as_ptr(tuple) as usize),
        Value::InfiniteSet(set) => Some(Arc::as_ptr(set) as usize),
        Value::LazySet(set) => Some(Arc::as_ptr(set) as usize),
        Value::LazyFn(function) => Some(Arc::as_ptr(function) as usize),
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::IntSet(_) => None,
    }
}

/// The address by which what a value holds counts once, `None` for one that holds nothing to
/// speak of: a scalar other than a long string.
fn held_address(value: &Value) -> Option<usize> {
    match value {
        Value::Str(string) if string.len() >= MEMBER_BYTES => {
            Some(Arc::as_ptr(string).cast::<u8>() as usize)
        }
        _ => collection_address(value),
    }
}

/// A reference to a collection that does not keep its members, `None` for a scalar.
pub(crate) fn weak_collection(value: &Value) -> Option<Weak<dyn Any>> {
    fn weak<T: Any>(collection: &Arc<T>) -> Weak<dyn Any> {
        Arc::<T>::downgrade(collection)
    }
    match value {
        Value::Set(set) => Some(weak(set)),
        Value::Fn(function) => Some(weak(function)),
        Value::Record(record) => Some(weak(record)),
        Value::Tuple(tuple) => Some(weak(tuple)),
        Value::InfiniteSet(set) => Some(weak(set)),
        Value::LazySet(set) => Some(weak(set)),
        Value::LazyFn(function) => Some(weak(function)),
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::IntSet(_) => None,
    }
}

fn weak_address(collection: &Weak<dyn Any>) -> usize {
    collection.as_ptr().cast::<u8>() as usize
}

fn is_same_definition(left: Option<&Arc<Expr>>, right: Option<&Arc<Expr>>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => Arc::ptr_eq(left, right),
        (None, None) => true,
        _ => false,
    }
}

/// The names free in `body`, `params` apart, and those of the operators it calls;
/// `None` when it reads anything that is no name, such as a primed variable, or has
/// an effect. A name `body` binds may be that of a state variable, as in an
/// extended module that does not know the variable.
fn names_read(body: &Expr, params: &[Arc<str>]) -> Option<BTreeSet<Arc<str>>> {
    let bound: RefCell<BTreeSet<Arc<str>>> = RefCell::new(params.iter().cloned().collect());
    let read: RefCell<BTreeSet<Arc<str>>> = RefCell::new(BTreeSet::new());
    let called: RefCell<BTreeSet<Arc<str>>> = RefCell::new(BTreeSet::new());
    let varies = with_state_vars_in_scope(|vars| {
        let reads_state = |name: &Arc<str>| {
            if bound.borrow().contains(name) || read.borrow().contains(name) {
                return false;
            }
            if !expr_references(body, name) {
                bound.borrow_mut().insert(name.clone());
                return false;
            }
            read.borrow_mut().insert(name.clone());
            vars.is_none()
        };
        visit_subexpressions(body, &|e| match node_read(e) {
            NodeRead::Nothing => false,
            NodeRead::Name(name) => reads_state(name),
            NodeRead::OldValue => reads_state(&Arc::from(OLD_VALUE)),
            NodeRead::Operator(name) => {
                called.borrow_mut().insert(name.clone());
                false
            }
            NodeRead::Varies => true,
        })
    });
    let names = read.into_inner().into_iter().chain(called.into_inner());
    (!varies).then(|| names.filter(|name| !params.contains(name)).collect())
}

/// Whether `expr` and the definitions it reaches have at most `limit` parts, each definition
/// counted once.
fn reaches_at_most(limit: usize, expr: &Expr, defs: &Definitions) -> bool {
    let parts = Cell::new(0);
    let reached: RefCell<BTreeSet<Arc<str>>> = RefCell::new(BTreeSet::new());
    let pending: RefCell<Vec<Arc<str>>> = RefCell::new(Vec::new());
    let is_too_large = |expr: &Expr| {
        visit_subexpressions(expr, &|part| {
            parts.set(parts.get() + 1);
            for name in names_of(part) {
                if defs.contains_key(name) && reached.borrow_mut().insert(name.clone()) {
                    pending.borrow_mut().push(name.clone());
                }
            }
            parts.get() > limit
        })
    };
    if is_too_large(expr) {
        return false;
    }
    loop {
        let Some(name) = pending.borrow_mut().pop() else {
            return true;
        };
        if definition(defs, &name).is_some_and(|found| is_too_large(&found.1)) {
            return false;
        }
    }
}

/// What evaluating one node reads beyond its subexpressions.
enum NodeRead<'a> {
    Nothing,
    Name(&'a Arc<str>),
    /// The value `@` is bound to.
    OldValue,
    /// The definition of an operator, by its name.
    Operator(&'a Arc<str>),
    /// The state, the run or an operator of an instance; or the node has an effect.
    Varies,
}

/// What evaluating `expr` itself reads. A kind of expression that is not listed
/// does not compile: whoever adds one decides here what a kept value depends on.
fn node_read(expr: &Expr) -> NodeRead<'_> {
    match expr {
        Expr::Var(name) => NodeRead::Name(name),
        Expr::OldValue => NodeRead::OldValue,
        Expr::FnCall(name, _) | Expr::CustomOp(name, _, _) => NodeRead::Operator(name),
        Expr::SelectSeq(_, operator) | Expr::SortSeq(_, operator) => match operator.as_ref() {
            Expr::Var(name) => NodeRead::Operator(name),
            _ => NodeRead::Nothing,
        },
        Expr::QualifiedCall(..)
        | Expr::Prime(_)
        | Expr::Unchanged(_)
        | Expr::EnabledOp(_)
        | Expr::InstanceEnabled(..)
        | Expr::BoxAction(..)
        | Expr::DiamondAction(..)
        | Expr::ActionCompose(..)
        | Expr::Always(_)
        | Expr::Eventually(_)
        | Expr::LeadsTo(..)
        | Expr::WeakFairness(..)
        | Expr::StrongFairness(..)
        | Expr::TLCGet(_)
        | Expr::ReplacedConstant(..)
        | Expr::TLCSet(..)
        | Expr::Print(..)
        | Expr::PrintT(_)
        | Expr::RandomElement(_)
        | Expr::JavaTime
        | Expr::SystemTime => NodeRead::Varies,
        Expr::TLCExt(operator, _) => match operator {
            TlcExtOperator::Trace | TlcExtOperator::GetOrDefault => NodeRead::Varies,
            TlcExtOperator::ModelValue | TlcExtOperator::Defer => NodeRead::Nothing,
        },
        Expr::Community(operator, _) => match operator {
            CommunityOperator::Unsupported(_) => NodeRead::Varies,
            CommunityOperator::SimplePath(_)
            | CommunityOperator::AreConnectedIn(_)
            | CommunityOperator::IsStronglyConnected
            | CommunityOperator::ConnectedComponents
            | CommunityOperator::IoEnv
            | CommunityOperator::Atoi
            | CommunityOperator::FoldSet
            | CommunityOperator::FoldFunction
            | CommunityOperator::FoldFunctionOnSet
            | CommunityOperator::FoldSeq
            | CommunityOperator::FoldBag
            | CommunityOperator::SetToSeq
            | CommunityOperator::Contains
            | CommunityOperator::Reduce => NodeRead::Nothing,
        },
        Expr::Lit(_)
        | Expr::RandomConstant(..)
        | Expr::Unparsed(_)
        | Expr::And(..)
        | Expr::Or(..)
        | Expr::Not(_)
        | Expr::Implies(..)
        | Expr::Equiv(..)
        | Expr::Eq(..)
        | Expr::Neq(..)
        | Expr::In(..)
        | Expr::NotIn(..)
        | Expr::Add(..)
        | Expr::Sub(..)
        | Expr::Mul(..)
        | Expr::Div(..)
        | Expr::Mod(..)
        | Expr::Exp(..)
        | Expr::Neg(_)
        | Expr::BitwiseAnd(..)
        | Expr::TransitiveClosure(_)
        | Expr::ReflexiveTransitiveClosure(_)
        | Expr::Lt(..)
        | Expr::Le(..)
        | Expr::Gt(..)
        | Expr::Ge(..)
        | Expr::SetEnum(_)
        | Expr::SetRange(..)
        | Expr::SetFilter(..)
        | Expr::SetMap(..)
        | Expr::Union(..)
        | Expr::Intersect(..)
        | Expr::SetMinus(..)
        | Expr::Cartesian(_)
        | Expr::Subset(..)
        | Expr::Powerset(_)
        | Expr::Cardinality(_)
        | Expr::IsFiniteSet(_)
        | Expr::BigUnion(_)
        | Expr::Exists(..)
        | Expr::Forall(..)
        | Expr::Choose(..)
        | Expr::ChooseUnbounded(..)
        | Expr::Unbounded(..)
        | Expr::FnApp(..)
        | Expr::FnDef(..)
        | Expr::Lambda(..)
        | Expr::FnMerge(..)
        | Expr::SingleFn(..)
        | Expr::Except(..)
        | Expr::Domain(_)
        | Expr::FunctionSet(..)
        | Expr::RecordLit(_)
        | Expr::RecordSet(_)
        | Expr::RecordAccess(..)
        | Expr::TupleLit(_)
        | Expr::TupleAccess(..)
        | Expr::MatchesTuple(..)
        | Expr::Len(_)
        | Expr::Head(_)
        | Expr::Tail(_)
        | Expr::Append(..)
        | Expr::Concat(..)
        | Expr::SubSeq(..)
        | Expr::SeqSet(_)
        | Expr::Assert(..)
        | Expr::Permutations(_)
        | Expr::TLCToString(_)
        | Expr::Any
        | Expr::TLCEval(_)
        | Expr::IsABag(_)
        | Expr::BagToSet(_)
        | Expr::SetToBag(_)
        | Expr::BagIn(..)
        | Expr::EmptyBag
        | Expr::BagAdd(..)
        | Expr::BagSub(..)
        | Expr::BagUnion(_)
        | Expr::SqSubseteq(..)
        | Expr::SubBag(_)
        | Expr::BagOfAll(..)
        | Expr::BagCardinality(_)
        | Expr::CopiesIn(..)
        | Expr::If(..)
        | Expr::Let(..)
        | Expr::Case(_)
        | Expr::LabeledAction(..) => NodeRead::Nothing,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{TuplePattern, Unmatched};
    use crate::eval::compare::{OnMismatch, with_on_mismatch};
    use crate::eval::error::EvalError;
    use crate::eval::global_state::with_state_vars;
    use crate::eval::infinite_sets;
    use crate::lazy_value::{LazySet, take_undecided};
    use std::cell::Cell;

    fn name(text: &str) -> Arc<str> {
        Arc::from(text)
    }

    fn var(text: &str) -> Expr {
        Expr::Var(name(text))
    }

    fn definition(body: Expr) -> (Vec<Arc<str>>, Arc<Expr>) {
        (Vec::new(), Arc::new(body))
    }

    fn powerset(body: Expr) -> Expr {
        Expr::Powerset(Box::new(body))
    }

    thread_local! {
        static COUNTINGS: Cell<usize> = const { Cell::new(0) };
    }

    /// Counts that the members of a collection are counted.
    pub(super) fn count_a_counting() {
        COUNTINGS.set(COUNTINGS.get() + 1);
    }

    fn numbered(count: &Cell<i64>) -> Result<Value> {
        count.set(count.get() + 1);
        Ok(Value::Int(count.get()))
    }

    /// The numbers of the evaluations whose values `expr` had in each `(name,
    /// value)` environment in turn, with the state variable `x`.
    fn evaluations(expr: &Expr, defs: &Definitions, bindings: &[(&str, i64)]) -> Vec<Value> {
        let count = Cell::new(0);
        let _run = keep_constant_expressions([expr], defs);
        with_state_vars(&[name("x")], || {
            bindings
                .iter()
                .map(|(bound, value)| {
                    let mut env = Env::new();
                    env.insert(name(bound), Value::Int(*value));
                    constant_value(expr, &mut env, defs, |_| numbered(&count)).unwrap()
                })
                .collect()
        })
    }

    fn ints(values: &[i64]) -> Vec<Value> {
        values.iter().copied().map(Value::Int).collect()
    }

    /// Large values are kept for the expressions of the spec, and for those made for the run
    /// only while they are within [`MADE_MEMBERS`] together.
    #[test]
    fn values_of_made_expressions_have_a_limit() {
        let half = || Value::set((0..MADE_MEMBERS as i64 / 2).map(Value::Int).collect());
        let expected = half();
        let made = [powerset(var("A")), powerset(var("B")), powerset(var("C"))];
        let defs = Definitions::new();
        let evaluations = |are_made: bool| {
            let own = if are_made { &[] } else { &made[..] };
            let _run = keep_constant_expressions(own, &defs);
            if are_made {
                know_expressions(made.iter().map(|expr| (expr, Origin::Walked)));
            }
            with_state_vars(&[], || {
                made.each_ref().map(|expr| {
                    let count = Cell::new(0);
                    for _ in 0..5 {
                        let evaluated = constant_value(expr, &mut Env::new(), &defs, |_| {
                            count.set(count.get() + 1);
                            Ok(half())
                        });
                        assert_eq!(evaluated.unwrap(), expected);
                    }
                    count.get()
                })
            })
        };
        assert_eq!(evaluations(false), [2, 2, 2]);
        assert_eq!(evaluations(true), [2, 5, 5]);
    }

    /// How often each of `exprs` is evaluated in five states, for a value of [`MADE_MEMBERS`],
    /// where `is_made` tells which the run made and `env` binds what they read.
    fn evaluations_beside_made(exprs: &[(Expr, bool)], env: &mut Env) -> Vec<usize> {
        let large = Value::set((0..MADE_MEMBERS as i64).map(Value::Int).collect());
        let defs = Definitions::new();
        let own = exprs.iter().filter(|(_, is_made)| !is_made);
        let _run = keep_constant_expressions(own.map(|(expr, _)| expr), &defs);
        let made = exprs.iter().filter(|(_, is_made)| *is_made);
        know_expressions(made.map(|(expr, _)| (expr, Origin::Walked)));
        let mut counts = vec![0; exprs.len()];
        with_state_vars(&[], || {
            for _ in 0..5 {
                for ((expr, _), count) in exprs.iter().zip(&mut counts) {
                    let evaluated = constant_value(expr, env, &defs, |_| {
                        *count += 1;
                        Ok(large.clone())
                    });
                    assert_eq!(evaluated.unwrap(), large);
                }
            }
        });
        counts
    }

    #[test]
    fn a_value_the_spec_uses_as_well_has_no_limit() {
        let both = |first, second| [(powerset(var("A")), first), (powerset(var("A")), second)];
        assert_eq!(
            evaluations_beside_made(&both(true, false), &mut Env::new()),
            [1, 1]
        );
        assert_eq!(
            evaluations_beside_made(&both(true, true), &mut Env::new()),
            [5, 5]
        );
    }

    #[test]
    fn what_a_made_expression_reads_counts_for_the_limit() {
        let (mut env, defs) = (Env::new(), Definitions::new());
        let large = Value::set((0..MADE_MEMBERS as i64).map(Value::Int).collect());
        env.insert(name("S"), large);
        let _run = keep_constant_expressions([], &defs);
        let made = powerset(var("S"));
        know_expressions([(&made, Origin::Walked)]);
        let evaluated = constant_value(&made, &mut env, &defs, |_| Ok(Value::Bool(true)));
        assert_eq!(evaluated.unwrap(), Value::Bool(true));
        RUN.with_borrow(|run| {
            let run = run.as_ref().unwrap();
            assert_eq!((run.constants.len(), run.made_members), (0, 0));
        });
    }

    /// What the values that `exprs`, made for the run, evaluate to count for the limit.
    fn made_members_after(exprs: &[(Expr, Value)], env: &mut Env) -> usize {
        let defs = Definitions::new();
        let _run = keep_constant_expressions([], &defs);
        know_expressions(exprs.iter().map(|(expr, _)| (expr, Origin::Walked)));
        with_state_vars(&[], || {
            for (expr, value) in exprs {
                constant_value(expr, env, &defs, |_| Ok(value.clone())).unwrap();
                constant_value(expr, env, &defs, |_| Ok(value.clone())).unwrap();
            }
        });
        RUN.with_borrow(|run| run.as_ref().unwrap().made_members)
    }

    #[test]
    fn what_a_lazy_value_holds_counts_for_the_limit() {
        let numbers = || Value::set((0..100).map(Value::Int).collect());
        let made = |set: LazySet| [(powerset(var("A")), set.into_value())];
        let of = |set| made_members_after(&made(set), &mut Env::new());
        assert_eq!(of(LazySet::Subsets(numbers())), 103);
        assert_eq!(of(LazySet::Functions(numbers(), numbers())), 205);
        let nested = LazySet::Subsets(LazySet::Subsets(numbers()).into_value());
        assert_eq!(of(nested), 105);
    }

    #[test]
    fn members_of_an_infinite_set_and_strings_count_by_their_size() {
        let numbers = Value::set((0..100).map(Value::Int).collect());
        let infinite = Value::InfiniteSet(Arc::new(
            crate::integer_set::IntegerSet::of(&Value::IntSet(crate::ast::IntDomain::Nat))
                .unwrap()
                .with_others(BTreeSet::from([numbers])),
        ));
        assert_eq!(members_within(&infinite, MADE_MEMBERS), Some(103));
        let long = Value::tuple(vec![Value::Str("a".repeat(100 * MEMBER_BYTES).into())]);
        assert_eq!(members_within(&long, MADE_MEMBERS), Some(102));
        assert_eq!(members_within(&long, 101), None);
    }

    #[test]
    fn the_last_collections_that_did_not_fit_are_remembered() {
        let defs = Definitions::new();
        let _run = keep_constant_expressions([], &defs);
        let large = || Value::set((0..100).map(Value::Int).collect());
        RUN.with_borrow_mut(|run| {
            let run = run.as_mut().unwrap();
            let first = large();
            assert_eq!(run.members_that_fit(&first, 50), None);
            assert_eq!(run.members_that_fit(&first, 40), None);
            assert_eq!(run.refused.len(), 1);
            assert_eq!(run.members_that_fit(&first, 101), Some(101));
            for _ in 0..2 * REFUSED {
                assert_eq!(run.members_that_fit(&large(), 50), None);
            }
            assert_eq!(run.refused.len(), REFUSED);
        });
    }

    #[test]
    fn a_collection_that_did_not_fit_is_not_kept() {
        let defs = Definitions::new();
        let _run = keep_constant_expressions([], &defs);
        let members = Arc::new((0..100).map(Value::Int).collect::<BTreeSet<_>>());
        RUN.with_borrow_mut(|run| {
            let run = run.as_mut().unwrap();
            let large = Value::Set(members.clone());
            assert_eq!(run.members_that_fit(&large, 50), None);
        });
        assert_eq!(Arc::strong_count(&members), 1);
    }

    /// The small collections that an expression reads after one there is no room for do not take
    /// its place among those that are remembered.
    #[test]
    fn a_collection_that_did_not_fit_is_remembered_beside_others() {
        let defs = Definitions::new();
        let _run = keep_constant_expressions([], &defs);
        let numbers = |members: usize| Value::set((0..members as i64).map(Value::Int).collect());
        let mut read = vec![numbers(MADE_MEMBERS)];
        read.extend((1..=REFUSED).map(numbers));
        RUN.with_borrow_mut(|run| {
            let run = run.as_mut().unwrap();
            assert!(!run.hold_within_limit(read.iter()));
            assert_eq!((run.held.len(), run.made_members), (0, 0));
            let (known, _) = &run.refused[0];
            assert_eq!(collection_address(&read[0]), Some(weak_address(known)));
            assert_eq!(run.refused.len(), 1);
        });
    }

    #[test]
    fn a_long_string_counts_for_the_limit() {
        let string = |bytes: usize| Value::Str("a".repeat(bytes).into());
        let of = |value| made_members_after(&[(powerset(var("A")), value)], &mut Env::new());
        assert_eq!(of(string(100 * MEMBER_BYTES)), 101);
        assert_eq!(of(string(MEMBER_BYTES - 1)), 0);
        let mut env = Env::new();
        env.insert(name("A"), string(100 * MEMBER_BYTES));
        let read = [(powerset(var("A")), Value::Bool(true))];
        assert_eq!(made_members_after(&read, &mut env), 101);
    }

    #[test]
    fn a_collection_several_made_expressions_read_counts_once() {
        let mut env = Env::new();
        env.insert(name("S"), Value::set((0..100).map(Value::Int).collect()));
        let reading = |made: Expr| {
            (
                Expr::Union(Box::new(var("S")), Box::new(made)),
                Value::Int(1),
            )
        };
        let made = [reading(var("A")), reading(var("B")), reading(var("C"))];
        assert_eq!(made_members_after(&made, &mut env), 101);
    }

    #[test]
    fn a_constant_is_evaluated_twice_then_reused_in_every_state() {
        let defs = Definitions::from([(name("C"), definition(var("K")))]);
        let states = [("x", 1), ("x", 2), ("x", 3), ("x", 4)];
        assert_eq!(
            evaluations(&powerset(var("C")), &defs, &states),
            ints(&[1, 2, 2, 2])
        );
    }

    #[test]
    fn an_expression_that_reads_the_state_is_evaluated_when_what_it_reads_changes() {
        let defs = Definitions::from([(name("S"), definition(var("x")))]);
        let states = [("x", 1), ("x", 1), ("x", 1), ("x", 2)];
        for read in ["x", "S"] {
            assert_eq!(
                evaluations(&powerset(var(read)), &defs, &states),
                ints(&[1, 2, 2, 3]),
                "reads {read}"
            );
        }
    }

    #[test]
    fn a_value_is_not_reused_for_another_value_of_a_name_read_through_a_definition() {
        let defs = Definitions::from([(name("D"), definition(var("n")))]);
        for read in ["n", "D"] {
            assert_eq!(
                evaluations(
                    &powerset(var(read)),
                    &defs,
                    &[("n", 1), ("n", 1), ("n", 1), ("n", 2), ("n", 1)]
                ),
                ints(&[1, 2, 2, 3, 4]),
                "reads {read}"
            );
        }
    }

    #[test]
    fn a_value_used_more_often_than_its_names_change_is_kept_on() {
        let defs = Definitions::new();
        let states: Vec<(&str, i64)> = (0..200).flat_map(|n| [("x", n); 3]).collect();
        let found = evaluations(&powerset(var("x")), &defs, &states);
        assert_eq!(found.last(), Some(&Value::Int(201)));
    }

    #[test]
    fn a_value_whose_names_change_at_each_use_is_kept_among_the_recent_ones() {
        let defs = Definitions::new();
        let changing = (0..100).map(|n| ("x", n));
        let states: Vec<(&str, i64)> = changing.chain([("x", 7), ("x", 8), ("x", 7)]).collect();
        let found = evaluations(&powerset(var("x")), &defs, &states);
        assert_eq!(found[100..], ints(&[101, 102, 101]));
    }

    #[test]
    fn a_value_rarely_found_among_the_recent_ones_is_given_up() {
        let defs = Definitions::new();
        let changing = (0..i64::from(TRIED_LOOKUPS) + 100).map(|n| ("x", n));
        let states: Vec<(&str, i64)> = changing.chain([("x", 7); 3]).collect();
        let found = evaluations(&powerset(var("x")), &defs, &states);
        let last = found.len() as i64;
        assert_eq!(found[found.len() - 3..], ints(&[last - 2, last - 1, last]));
    }

    #[test]
    fn recent_values_are_shared_by_copies_and_have_a_limited_size() {
        let evaluated_again = |members: usize| {
            let (copies, defs) = ([powerset(var("x")), powerset(var("x"))], Definitions::new());
            let _run = keep_constant_expressions(&copies, &defs);
            let count = Cell::new(0);
            with_state_vars(&[name("x")], || {
                let evaluate = |copy: usize, value: i64| {
                    let mut env = Env::new();
                    env.insert(name("x"), Value::Int(value));
                    let set = (0..members as i64).map(Value::Int).collect();
                    constant_value(&copies[copy], &mut env, &defs, |_| {
                        count.set(count.get() + 1);
                        Ok(Value::set(set))
                    })
                    .unwrap();
                };
                (0..100).for_each(|value| evaluate(0, value));
                evaluate(1, 98);
                count.set(0);
                evaluate(1, 99);
            });
            count.get()
        };
        assert_eq!(evaluated_again(10), 0);
        assert_eq!(evaluated_again(RECENT_MEMBERS), 1);
    }

    /// `[f EXCEPT ![key] = value]`
    fn except(key: Expr, value: Expr) -> Expr {
        Expr::Except(Box::new(var("f")), vec![(vec![key], value)])
    }

    #[test]
    fn a_value_is_not_reused_for_another_old_value() {
        let states = [("@", 1), ("@", 1), ("@", 1), ("@", 2), ("@", 1)];
        let defs = Definitions::from([(name("Op"), definition(powerset(Expr::OldValue)))]);
        for reads_it in [
            Expr::OldValue,
            var("Op"),
            except(Expr::OldValue, var("K")),
            except(except(Expr::OldValue, var("K")), Expr::OldValue),
        ] {
            assert_eq!(
                evaluations(&powerset(reads_it.clone()), &defs, &states),
                ints(&[1, 2, 2, 3, 4]),
                "{reads_it:?}"
            );
        }
    }

    #[test]
    fn an_old_value_bound_inside_is_no_read() {
        let states = [("@", 1), ("@", 2), ("@", 3)];
        assert_eq!(
            evaluations(
                &powerset(except(var("K"), powerset(Expr::OldValue))),
                &Definitions::new(),
                &states
            ),
            ints(&[1, 2, 2])
        );
    }

    #[test]
    fn what_reads_the_run_or_has_an_effect_is_evaluated_each_time() {
        let level = Expr::Lit(Value::Str(name("level")));
        for body in [
            Expr::TLCGet(Box::new(level.clone())),
            Expr::RandomElement(Box::new(var("S"))),
            Expr::PrintT(Box::new(level)),
            Expr::JavaTime,
        ] {
            let defs = Definitions::from([(name("D"), definition(body.clone()))]);
            assert_eq!(
                evaluations(&powerset(var("D")), &defs, &[("x", 1); 3]),
                ints(&[1, 2, 3]),
                "{body:?}"
            );
        }
    }

    #[test]
    fn a_value_is_not_reused_under_another_definition_of_a_name() {
        let expr = powerset(var("F"));
        let run_defs = Definitions::from([(name("F"), definition(var("K")))]);
        let shadowed = Definitions::from([(name("F"), definition(var("L")))]);
        let undefined = Definitions::new();
        for (first, second) in [(&run_defs, &shadowed), (&undefined, &shadowed)] {
            let count = Cell::new(0);
            let _run = keep_constant_expressions([&expr], first);
            let values: Vec<Value> = with_state_vars(&[], || {
                [first, first, second, second, first]
                    .into_iter()
                    .map(|defs| {
                        constant_value(&expr, &mut Env::new(), defs, |_| numbered(&count)).unwrap()
                    })
                    .collect()
            });
            assert_eq!(values, ints(&[1, 2, 3, 4, 2]));
        }
    }

    #[test]
    fn a_failed_evaluation_is_repeated() {
        let expr = powerset(var("K"));
        let defs = Definitions::new();
        let _run = keep_constant_expressions([&expr], &defs);
        with_state_vars(&[], || {
            for _ in 0..4 {
                let failed = constant_value(&expr, &mut Env::new(), &defs, |_| {
                    Err(EvalError::domain_error("fails"))
                });
                assert!(failed.is_err(), "{failed:?}");
            }
        });
    }

    #[test]
    fn an_assume_works_out_what_an_expression_reads_at_its_second_evaluation() {
        let assumes = [powerset(var("K"))];
        let defs = Definitions::new();
        let count = Cell::new(0);
        let _run = keep_while_assuming(&assumes, &defs);
        let evaluate =
            || constant_value(&assumes[0], &mut Env::new(), &defs, |_| numbered(&count)).unwrap();
        let constants = || RUN.with_borrow(|run| run.as_ref().unwrap().constants.len());
        with_state_vars(&[], || {
            assert_eq!((evaluate(), constants()), (Value::Int(1), 0));
            assert_eq!((evaluate(), constants()), (Value::Int(2), 1));
            assert_eq!([evaluate(), evaluate()], [Value::Int(3), Value::Int(3)]);
        });
    }

    /// The members of `S` are counted once, however often `p` changes beside it.
    #[test]
    fn a_collection_read_with_a_name_that_changes_is_counted_once() {
        let assumes = [Expr::SetMinus(Box::new(var("S")), Box::new(var("p")))];
        let defs = Definitions::new();
        let _run = keep_while_assuming(&assumes, &defs);
        let mut env = Env::new();
        env.insert(name("S"), Value::set((0..100).map(Value::Int).collect()));
        let before = COUNTINGS.get();
        with_state_vars(&[], || {
            for point in 0..10 {
                env.insert(name("p"), Value::Int(point));
                for _ in 0..3 {
                    let value = constant_value(&assumes[0], &mut env, &defs, |_| Ok(Value::Int(0)));
                    assert_eq!(value.unwrap(), Value::Int(0));
                }
            }
        });
        assert_eq!(COUNTINGS.get() - before, 1);
    }

    /// The members of a large collection in a record made again for each `p` are not counted for
    /// each: the expression that reads the record is given up at the first change.
    #[test]
    fn a_large_collection_in_what_replaces_another_value_is_not_counted_again() {
        let assumes = [Expr::SetMinus(Box::new(var("S")), Box::new(var("T")))];
        let defs = Definitions::new();
        let _run = keep_while_assuming(&assumes, &defs);
        let mut env = Env::new();
        let members = REPLACING_MEMBERS_OF_ASSUMES as i64 + 1;
        let large = Value::set((0..members).map(Value::Int).collect());
        let before = COUNTINGS.get();
        with_state_vars(&[], || {
            for point in 0..10 {
                let made = Value::tuple(vec![large.clone(), Value::Int(point)]);
                env.insert(name("S"), made);
                for _ in 0..3 {
                    let value = constant_value(&assumes[0], &mut env, &defs, |_| Ok(Value::Int(0)));
                    assert_eq!(value.unwrap(), Value::Int(0));
                }
            }
        });
        assert_eq!(COUNTINGS.get() - before, 1);
    }

    /// Working out what an expression reads waits until the expression was evaluated in
    /// proportion to what it reaches, so a chain of definitions takes no time quadratic in its
    /// length.
    #[test]
    fn what_reaches_much_is_looked_into_after_more_evaluations() {
        let called = name("Called");
        let assumes = [powerset(Expr::Var(called.clone()))];
        let large = Expr::SetEnum(vec![var("K"); 3 * PARTS_PER_EVALUATION]);
        let defs = Definitions::from([(called, (vec![], Arc::new(large)))]);
        let _run = keep_while_assuming(&assumes, &defs);
        let constants_after = |evaluations: usize| {
            for _ in 0..evaluations {
                let value =
                    constant_value(&assumes[0], &mut Env::new(), &defs, |_| Ok(Value::Int(0)));
                assert_eq!(value.unwrap(), Value::Int(0));
            }
            RUN.with_borrow(|run| run.as_ref().unwrap().constants.len())
        };
        with_state_vars(&[], || {
            assert_eq!(constants_after(3), 0);
            assert_eq!(constants_after(1), 1);
        });
    }

    #[test]
    fn what_an_assume_keeps_has_a_limit() {
        let assumes = [powerset(var("K"))];
        let defs = Definitions::new();
        let _run = keep_while_assuming(&assumes, &defs);
        let large = Value::set((0..=MADE_MEMBERS as i64).map(Value::Int).collect());
        with_state_vars(&[], || {
            for _ in 0..5 {
                let value =
                    constant_value(&assumes[0], &mut Env::new(), &defs, |_| Ok(large.clone()));
                assert_eq!(value.unwrap(), large);
            }
        });
        RUN.with_borrow(|run| {
            let run = run.as_ref().unwrap();
            assert!(
                run.constants
                    .iter()
                    .all(|constant| constant.known.is_none())
            );
            assert_eq!(run.made_members, 0);
        });
    }

    #[test]
    fn a_value_found_where_a_mismatch_is_false_is_not_kept() {
        let expr = powerset(var("K"));
        let defs = Definitions::new();
        let count = Cell::new(0);
        let _run = keep_constant_expressions([&expr], &defs);
        with_state_vars(&[], || {
            let evaluate =
                || constant_value(&expr, &mut Env::new(), &defs, |_| numbered(&count)).unwrap();
            let lenient: Vec<Value> =
                with_on_mismatch(OnMismatch::False, || (0..3).map(|_| evaluate()).collect());
            assert_eq!(lenient, ints(&[1, 2, 3]));
            assert_eq!(evaluate(), Value::Int(4));
            assert_eq!(evaluate(), Value::Int(4));
        });
    }

    #[test]
    fn a_test_against_a_tuple_of_names_reads_its_value_and_is_told_apart_by_its_pattern() {
        let tuple = |length| TuplePattern::Tuple(vec![TuplePattern::Name; length]);
        let test = |pattern, unmatched| {
            powerset(Expr::MatchesTuple(
                Box::new(var("n")),
                Box::new(pattern),
                unmatched,
                Vec::new(),
            ))
        };
        let pair = test(tuple(2), Unmatched::Skipped);
        for other in [
            test(tuple(3), Unmatched::Skipped),
            test(tuple(2), Unmatched::Unspecified),
        ] {
            assert_ne!(fingerprint(&pair), fingerprint(&other), "{other:?}");
        }
        let states = [("n", 1), ("n", 1), ("n", 1), ("n", 2)];
        assert_eq!(
            evaluations(&pair, &Definitions::new(), &states),
            ints(&[1, 2, 2, 3])
        );
    }

    #[test]
    fn copies_of_an_expression_share_its_value() {
        let (left, right) = (powerset(var("K")), powerset(var("K")));
        let defs = Definitions::new();
        let count = Cell::new(0);
        let _run = keep_constant_expressions([&left, &right], &defs);
        let values: Vec<Value> = with_state_vars(&[], || {
            [&left, &right, &left, &right]
                .into_iter()
                .map(|expr| {
                    constant_value(expr, &mut Env::new(), &defs, |_| numbered(&count)).unwrap()
                })
                .collect()
        });
        assert_eq!(values, ints(&[1, 2, 2, 2]));
    }

    fn zero_to_100() -> Value {
        Value::set((0..=100).map(Value::Int).collect())
    }

    /// The numbers of the evaluations whose values `expr` had with `n` bound to each of
    /// `values` in turn.
    fn evaluations_for(expr: &Expr, values: &[&Value]) -> Vec<Value> {
        let count = Cell::new(0);
        let defs = Definitions::new();
        let _run = keep_constant_expressions([expr], &defs);
        with_state_vars(&[], || {
            values
                .iter()
                .map(|value| {
                    let mut env = Env::new();
                    env.insert(name("n"), (*value).clone());
                    constant_value(expr, &mut env, &defs, |_| numbered(&count)).unwrap()
                })
                .collect()
        })
    }

    fn above_in_nat(least: i64) -> Value {
        let above = Expr::Gt(Box::new(var("m")), Box::new(Expr::Lit(Value::Int(least))));
        let nat = Value::IntSet(crate::ast::IntDomain::Nat);
        infinite_sets::filter(&name("m"), nat, &above, &Env::new(), &Definitions::new())
    }

    /// Whether two sets held by their parts are equal is an error to ask, which looking up
    /// a value must not raise.
    #[test]
    fn sets_held_by_their_parts_are_told_apart_without_an_undecided_comparison() {
        let inside: [fn(Value) -> Value; 3] = [
            |set| set,
            |set| Value::set([set].into()),
            |set| Value::tuple(vec![Value::Int(1), set]),
        ];
        for holding in inside {
            let [first, second] = [5, 6].map(|least| holding(above_in_nat(least)));
            assert_eq!(
                evaluations_for(&powerset(var("n")), &[&first, &first, &first, &second]),
                ints(&[1, 2, 2, 3])
            );
            assert!(!is_undecided_noted());
        }
    }

    /// An undecided comparison is an error where the evaluation ends, so what was found
    /// with one is not kept.
    #[test]
    fn a_value_found_with_an_undecided_comparison_is_not_kept() {
        let expr = powerset(var("K"));
        let defs = Definitions::new();
        let count = Cell::new(0);
        let _run = keep_constant_expressions([&expr], &defs);
        with_state_vars(&[], || {
            for evaluation in 1..=4 {
                let value = constant_value(&expr, &mut Env::new(), &defs, |_| {
                    let _ = above_in_nat(5) == above_in_nat(6);
                    numbered(&count)
                });
                assert_eq!(value.unwrap(), Value::Int(evaluation));
                assert!(take_undecided().is_some());
            }
        });
    }

    /// Finding that two sets are equal reads all their members, at every use: a set built
    /// again counts as another value.
    #[test]
    fn a_value_is_not_reused_for_an_equal_set_built_again() {
        let (first, again) = (zero_to_100(), zero_to_100());
        assert_eq!(
            evaluations_for(
                &powerset(var("n")),
                &[&first, &first, &first, &again, &first]
            ),
            ints(&[1, 2, 2, 3, 4])
        );
    }

    #[test]
    fn nothing_is_reused_after_the_run_or_its_instances_end() {
        let expr = powerset(var("K"));
        let defs = Definitions::new();
        let count = Cell::new(0);
        let evaluate = || {
            with_state_vars(&[], || {
                constant_value(&expr, &mut Env::new(), &defs, |_| numbered(&count)).unwrap()
            })
        };
        let run = keep_constant_expressions([&expr], &defs);
        assert_eq!(
            [evaluate(), evaluate(), evaluate()].to_vec(),
            ints(&[1, 2, 2])
        );
        drop(run);
        assert_eq!(evaluate(), Value::Int(3));
        let _run = keep_constant_expressions([&expr], &defs);
        assert_eq!(
            [evaluate(), evaluate(), evaluate()].to_vec(),
            ints(&[4, 5, 5])
        );
        crate::eval::global_state::clear_resolved_instances();
        assert_eq!(evaluate(), Value::Int(6));
    }

    /// An expression evaluated for another value each time holds none of them; a copy that
    /// still has the value it had keeps the one they shared.
    #[test]
    fn a_value_is_dropped_when_no_expression_has_it_any_more() {
        let (left, right) = (powerset(var("n")), powerset(var("n")));
        let defs = Definitions::new();
        let _run = keep_constant_expressions([&left, &right], &defs);
        let held = || {
            RUN.with(|run| {
                let run = run.borrow();
                let constants = &run.as_ref().unwrap().constants;
                let known = constants.iter().filter(|c| c.known.is_some()).count();
                (known, constants.iter().map(|c| c.read.len()).sum::<usize>())
            })
        };
        let evaluate = |expr: &Expr, n: i64| {
            let mut env = Env::new();
            env.insert(name("n"), Value::Int(n));
            constant_value(expr, &mut env, &defs, |_| Ok(zero_to_100())).unwrap();
        };
        with_state_vars(&[], || {
            for expr in [&left, &left, &right] {
                evaluate(expr, 1);
            }
            assert_eq!(held(), (1, 1));
            for n in 2..=2 * TRIED_CHANGES as i64 {
                evaluate(&left, n);
                evaluate(&right, -n);
            }
            assert_eq!(held(), (0, 0));
        });
    }

    /// How often `expr` was evaluated for `uses` uses of it.
    fn evaluations_of(expr: &Expr, defs: &Definitions, uses: usize) -> usize {
        let count = Cell::new(0);
        let mut env = Env::new();
        let _run = keep_constant_expressions([expr], defs);
        with_state_vars(&[], || {
            for _ in 0..uses {
                constant_value(expr, &mut env, defs, |env| {
                    count.set(count.get() + 1);
                    crate::eval::core::eval_node(expr, env, defs)
                })
                .unwrap();
            }
        });
        count.get()
    }

    fn above(domain: Expr) -> Expr {
        Expr::SetFilter(
            name("n"),
            Box::new(domain),
            Box::new(Expr::Gt(
                Box::new(var("n")),
                Box::new(Expr::Lit(Value::Int(5))),
            )),
        )
    }

    fn up_to(last: i64) -> Expr {
        Expr::SetRange(
            Box::new(Expr::Lit(Value::Int(0))),
            Box::new(Expr::Lit(Value::Int(last))),
        )
    }

    fn at_one(function: &str) -> Expr {
        Expr::SetMap(
            name("i"),
            Box::new(up_to(1)),
            Box::new(Expr::FnApp(
                Box::new(var(function)),
                Box::new(Expr::Lit(Value::Int(1))),
            )),
        )
    }

    /// `[i \in 0..3 |-> CHOOSE m \in {n \in domain : n > 5} : TRUE]`
    fn least_above_five(domain: Expr) -> Expr {
        Expr::FnDef(
            name("i"),
            Box::new(up_to(3)),
            Box::new(Expr::Choose(
                name("m"),
                Box::new(above(domain)),
                Box::new(Expr::Lit(Value::Bool(true))),
            )),
        )
    }

    /// `{n \in 0..9 : \E m \in domain : m = n}`
    fn those_in(domain: Expr) -> Expr {
        let equal = Expr::Eq(Box::new(var("m")), Box::new(var("n")));
        let found = Expr::Exists(name("m"), Box::new(domain), Box::new(equal));
        Expr::SetFilter(name("n"), Box::new(up_to(9)), Box::new(found))
    }

    #[test]
    fn a_filter_and_a_function_are_kept() {
        let defs = Definitions::from([(name("F"), definition(least_above_five(up_to(9))))]);
        for expr in [
            those_in(up_to(9)),
            above(Expr::Lit(Value::IntSet(crate::ast::IntDomain::Nat))),
            at_one("F"),
        ] {
            assert_eq!(evaluations_of(&expr, &defs, 4), 2, "{expr:?}");
        }
    }
}
