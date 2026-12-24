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
//! not decide ([`crate::lazy_value`]). Neither is a value found by enumerating `Nat` or
//! `Int` within the bound, which may be only a part of the value: what uses it must see
//! the enumeration each time.
//! An expression whose names change value between two evaluations is not looked
//! up any more: it depends on a bound variable or parameter.
//!
//! Expressions are identified by address. Only those a run starts with are known:
//! the run borrows them, or ends when the resolved instances they are in are
//! replaced, so no other expression can take the address of one. A run keeps at most
//! one value for each costly expression of its spec, from the second evaluation on, so a
//! set built once, to enumerate the initial states say, is not kept at all. The number of
//! values is bounded by the size of the spec; the size of one is not, as with the
//! constants TLC keeps. A value is dropped when the names it was found for change, so an
//! expression evaluated for ever new values holds none. A function keeps its values at a
//! limited number of points of limited size ([`KeptFunction`]).

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::hash::{BuildHasherDefault, DefaultHasher, Hash, Hasher};
use std::marker::PhantomData;
use std::rc::Rc;
use std::sync::Arc;

use super::Definitions;
use super::ast_utils::{definition, expr_references, instance_operator, visit_subexpressions};
use super::bounded_integers::{enumerations_ever, repeat_enumeration};
use super::compare::mismatch_is_false;
use super::error::Result;
use super::global_state::{RESOLVED_INSTANCES, with_state_vars_in_scope};
use super::recursive::{KeptFunction, is_small_value};
use crate::ast::{CommunityOperator, Env, Expr, OLD_VALUE, TlcExtOperator, Value};
use crate::lazy_value::{is_undecided_noted, lazy_part};

/// How many points of a constant function are kept between two applications: a
/// function over an infinite domain can be applied to a new point in every state.
const KEPT_POINTS: usize = 4096;

#[derive(Clone)]
enum Known {
    Value(Value),
    Function(Rc<KeptFunction>),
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
struct Constant {
    reads: Reads,
    read: ReadValues,
    known: Option<Known>,
    users: usize,
}

#[derive(Clone, Copy)]
enum Entry {
    Unvisited,
    Varies,
    Constant(usize),
}

/// Hashes an address by multiplying it, which spreads its bits enough: every
/// costly expression looks itself up at each evaluation.
#[derive(Default)]
struct AddressHasher(u64);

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
    built: HashMap<Arc<str>, Vec<BuiltFunction>>,
}

thread_local! {
    static RUN: RefCell<Option<Run>> = const { RefCell::new(None) };
}

/// Keeps the values of a run's constant expressions until dropped, then restores
/// those of an enclosing run.
pub(crate) struct ConstantExpressions<'a> {
    enclosing: Option<Run>,
    expressions: PhantomData<&'a Expr>,
}

impl Drop for ConstantExpressions<'_> {
    fn drop(&mut self) {
        let enclosing = self.enclosing.take();
        RUN.with(|run| *run.borrow_mut() = enclosing);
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

fn address(expr: &Expr) -> usize {
    std::ptr::from_ref(expr) as usize
}

/// Starts a run over `expressions`, `defs` and the resolved instances, whose
/// constant expressions keep their values while the returned scope lives.
pub(crate) fn keep_constant_expressions<'a>(
    expressions: impl IntoIterator<Item = &'a Expr>,
    defs: &'a Definitions,
) -> ConstantExpressions<'a> {
    let entries = RefCell::new(HashMap::default());
    let register = |expr: &Expr| {
        visit_subexpressions(expr, &|e| {
            if is_costly(e) {
                entries.borrow_mut().insert(address(e), Entry::Unvisited);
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
        built: HashMap::new(),
    };
    ConstantExpressions {
        enclosing: RUN.with(|current| current.borrow_mut().replace(run)),
        expressions: PhantomData,
    }
}

/// Ends the run in progress, whose expressions are no longer known to live.
pub(super) fn forget_constant_expressions() {
    RUN.with(|run| *run.borrow_mut() = None);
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
    )
}

enum Lookup {
    /// The value the expression evaluates to here.
    Known(Known),
    /// The expression kept no value yet, and evaluates to one to keep.
    Keep,
    /// The expression is evaluated without keeping its value.
    Evaluate,
}

impl Run {
    fn lookup(&mut self, expr: &Expr, env: &Env, defs: &Definitions) -> Lookup {
        let index = match self.entries.get(&address(expr)) {
            None | Some(Entry::Varies) => return Lookup::Evaluate,
            Some(Entry::Constant(index)) => *index,
            Some(Entry::Unvisited) => match self.visit(expr, env, defs) {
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
            constant.users -= 1;
            if constant.users == 0 {
                constant.known = None;
                constant.read.clear();
            }
            self.entries.insert(address(expr), Entry::Varies);
            return Lookup::Evaluate;
        }
        constant.known.clone().map_or(Lookup::Keep, Lookup::Known)
    }

    /// The constant that `expr`, evaluated for the first time, shares with an
    /// expression evaluated before, or `None` when there is none.
    fn visit(&mut self, expr: &Expr, env: &Env, defs: &Definitions) -> Option<usize> {
        let Some(reads) = Reads::of(expr, defs, InstanceOperators::Vary) else {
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
        let index = shared.unwrap_or(self.constants.len());
        if shared.is_none() {
            self.constants.push(Constant {
                read: reads.values(env),
                reads,
                known: None,
                users: 0,
            });
            self.alike.entry(written).or_default().push(index);
        }
        self.entries.insert(address(expr), Entry::Constant(index));
        self.constants[index].users += 1;
        shared
    }

    /// Keeps `known` for `expr`. A value takes the place of those its
    /// subexpressions kept while it was evaluated, all but the first
    /// `kept_before`: it is not evaluated again, so they are not needed.
    fn keep(&mut self, expr: &Expr, known: Known, kept_before: usize) {
        let Some(&Entry::Constant(index)) = self.entries.get(&address(expr)) else {
            return;
        };
        if matches!(known, Known::Value(_)) {
            for inner in self.kept.split_off(kept_before.min(self.kept.len())) {
                self.constants[inner].known = None;
            }
        }
        self.constants[index].known = Some(known);
        self.kept.push(index);
    }
}

/// Keeps nothing for `expr` from now on.
fn never_keep(expr: &Expr) {
    RUN.with(|run| {
        if let Some(run) = run.borrow_mut().as_mut()
            && let Some(Entry::Constant(index)) = run.entries.insert(address(expr), Entry::Varies)
        {
            run.constants[index].known = None;
            run.constants[index].users -= 1;
        }
    });
}

fn lookup(expr: &Expr, env: &Env, defs: &Definitions) -> Lookup {
    RUN.with(|run| match run.borrow_mut().as_mut() {
        Some(run) => run.lookup(expr, env, defs),
        None => Lookup::Evaluate,
    })
}

fn kept_so_far() -> usize {
    RUN.with(|run| run.borrow().as_ref().map_or(0, |run| run.kept.len()))
}

fn keep(expr: &Expr, value: Known, kept_before: usize) {
    RUN.with(|run| {
        if let Some(run) = run.borrow_mut().as_mut() {
            run.keep(expr, value, kept_before);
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
    match lookup(expr, env, defs) {
        Lookup::Known(Known::Value(value)) => Ok(value),
        Lookup::Keep if !mismatch_is_false() => {
            let kept_before = kept_so_far();
            let enumerations = enumerations_ever();
            let value = evaluate(env)?;
            if is_undecided_noted() {
                return Ok(value);
            }
            if enumerations_ever() == enumerations {
                keep(expr, Known::Value(value.clone()), kept_before);
            } else {
                never_keep(expr);
            }
            Ok(value)
        }
        _ => evaluate(env),
    }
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
        Lookup::Keep => {
            let function = Rc::<KeptFunction>::default();
            keep(expr, Known::Function(function.clone()), kept_so_far());
            function
        }
        _ => return apply(Rc::default(), env),
    };
    let enumerations = enumerations_ever();
    let result = apply(function, env);
    if enumerations_ever() != enumerations {
        never_keep(expr);
    }
    result
}

/// The body of a definition, held so that no other one takes its address. `alike` when
/// one that is equal may stand for it: not when it holds a collection written into it as
/// a value, which [`is_known_same`] would not compare.
struct WrittenBody {
    body: Arc<Expr>,
    alike: bool,
}

impl WrittenBody {
    fn of(body: &Arc<Expr>) -> Self {
        let holds_collection =
            |e: &Expr| matches!(e, Expr::Lit(value) if collection_address(value).is_some());
        WrittenBody {
            body: body.clone(),
            alike: !visit_subexpressions(body, &holds_collection),
        }
    }

    fn is(&self, other: &Arc<Expr>) -> bool {
        Arc::ptr_eq(&self.body, other) || (self.alike && self.body == *other)
    }
}

/// A function definition that `DOMAIN` built without an error, with what it reads, or
/// one that reads the state (`None`), which is built at every use.
struct BuiltFunction {
    function: WrittenBody,
    reads: Option<BuiltReads>,
}

/// The names a built function reads, the definition behind each, and what they stood
/// for each time.
struct BuiltReads {
    names: Vec<Arc<str>>,
    definitions: Vec<Option<(Vec<Arc<str>>, WrittenBody)>>,
    from: Vec<BuiltFrom>,
}

/// The values of [`BuiltReads::names`] a function was built from. `lenient` when it was
/// built where a mismatch is FALSE, which shows nothing for where it is an error.
struct BuiltFrom {
    values: ReadValues,
    enumerated: bool,
    lenient: bool,
}

impl BuiltFunction {
    fn of(function: &Arc<Expr>, defs: &Definitions) -> Self {
        let reads = Reads::of(function, defs, InstanceOperators::Followed);
        BuiltFunction {
            function: WrittenBody::of(function),
            reads: reads.map(|reads| BuiltReads {
                definitions: reads
                    .names
                    .iter()
                    .map(|name| {
                        defs.get(name)
                            .map(|(params, body)| (params.clone(), WrittenBody::of(body)))
                    })
                    .collect(),
                names: reads.names,
                from: Vec::new(),
            }),
        }
    }

    /// Whether this is `function`, written alike, with the same definitions of what it
    /// reads: equal ones, since a `LET` around it is evaluated again at each use.
    fn is(&self, function: &Arc<Expr>, defs: &Definitions) -> bool {
        self.function.is(function)
            && self
                .reads
                .as_ref()
                .is_none_or(|reads| reads.are_defined_alike(defs))
    }
}

impl BuiltReads {
    fn are_defined_alike(&self, defs: &Definitions) -> bool {
        self.names
            .iter()
            .zip(&self.definitions)
            .all(|(name, definition)| match (definition, defs.get(name)) {
                (Some((params, body)), Some((found_params, found))) => {
                    body.is(found) && params == found_params
                }
                (definition, found) => definition.is_none() && found.is_none(),
            })
    }

    /// What the function was built from when it was from the values in `env`.
    fn built_from(&self, env: &Env) -> Option<&BuiltFrom> {
        let found: Vec<Option<&Value>> = self.names.iter().map(|name| env.get(name)).collect();
        self.from.iter().rev().find(|from| {
            (!from.lenient || mismatch_is_false())
                && from
                    .values
                    .iter()
                    .zip(&found)
                    .all(|(read, found)| match (read, found) {
                        (Some(read), Some(found)) => is_same_value(read, found),
                        (read, found) => read.is_none() && found.is_none(),
                    })
        })
    }

    fn note(&mut self, env: &Env, enumerated: bool) {
        let from = BuiltFrom {
            values: self
                .names
                .iter()
                .map(|name| env.get(name).cloned())
                .collect(),
            enumerated,
            lenient: mismatch_is_false(),
        };
        if self.from.len() >= BUILT_FROM {
            self.from.clear();
        }
        let is_large = |from: &BuiltFrom| !from.is_small();
        if is_large(&from)
            && self.from.iter().filter(|from| is_large(from)).count() >= BUILT_FROM_LARGE
            && let Some(oldest) = self.from.iter().position(is_large)
        {
            self.from.remove(oldest);
        }
        self.from.push(from);
    }
}

impl BuiltFrom {
    fn is_small(&self) -> bool {
        self.values.iter().flatten().all(is_small_value)
    }
}

/// How many functions of one name that `DOMAIN` built are remembered: those of the
/// `LET`s that use the name, and the copies of one with a scalar of the state in it.
const BUILT_FUNCTIONS: usize = 8;

/// From how many values of what it reads a function is remembered to have been built.
const BUILT_FROM: usize = 256;

/// How many of these may be large collections.
const BUILT_FROM_LARGE: usize = 4;

/// Whether `DOMAIN` built the function `name`, defined as `function`, in this run without
/// an error, and would build it from the same values again. Only that is remembered, not
/// the function, and never that a build failed.
pub(super) fn was_built(
    name: &Arc<str>,
    function: &Arc<Expr>,
    env: &Env,
    defs: &Definitions,
) -> bool {
    let enumerated = RUN.with(|run| {
        let run = run.borrow();
        let built = run.as_ref()?.built.get(name)?;
        let built = built.iter().find(|built| built.is(function, defs))?;
        let from = built.reads.as_ref()?.built_from(env)?;
        Some(from.enumerated)
    });
    if enumerated == Some(true) {
        repeat_enumeration();
    }
    enumerated.is_some()
}

/// `build` run for `DOMAIN` of the function `name`, defined as `function`, and its success
/// remembered for [`was_built`].
pub(super) fn build_and_note(
    name: &Arc<str>,
    function: &Arc<Expr>,
    env: &mut Env,
    defs: &Definitions,
    build: impl FnOnce(&mut Env) -> Result<Value>,
) -> Result<Value> {
    let enumerations = enumerations_ever();
    let value = build(env)?;
    let enumerated = enumerations_ever() != enumerations;
    RUN.with(|run| {
        let mut run = run.borrow_mut();
        let Some(run) = run.as_mut() else {
            return;
        };
        let built = run.built.entry(name.clone()).or_default();
        let known = built.iter().position(|built| built.is(function, defs));
        let position = known.unwrap_or_else(|| {
            if built.len() >= BUILT_FUNCTIONS {
                built.clear();
            }
            built.push(BuiltFunction::of(function, defs));
            built.len() - 1
        });
        if let Some(reads) = &mut built[position].reads {
            reads.note(env, enumerated);
        }
    });
    Ok(value)
}

impl Reads {
    /// What evaluating `expr` in `defs` reads, or `None` when it reads the state
    /// or anything else that is no name, or has an effect.
    fn of(expr: &Expr, defs: &Definitions, instances: InstanceOperators) -> Option<Self> {
        let mut names = names_read(expr, &[], instances)?;
        let mut pending: Vec<Arc<str>> = names.iter().cloned().collect();
        while let Some(name) = pending.pop() {
            let Some(found) = definition(defs, &name) else {
                continue;
            };
            let (params, body) = found.as_ref();
            for read in names_read(body, params, instances)? {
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
fn is_known_same(left: &Value, right: &Value) -> bool {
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

/// Whether `left` and `right` are equal, without comparing the parts of one that holds a
/// set or function by them.
fn is_same_value(left: &Value, right: &Value) -> bool {
    is_known_same(left, right)
        || (lazy_part(left).is_none() && lazy_part(right).is_none() && left == right)
}

/// The address of a collection, `None` for a scalar.
fn collection_address(value: &Value) -> Option<usize> {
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

fn is_same_definition(left: Option<&Arc<Expr>>, right: Option<&Arc<Expr>>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => Arc::ptr_eq(left, right),
        (None, None) => true,
        _ => false,
    }
}

/// The names free in `body`, `params` apart, and those of the operators it calls;
/// `None` when it reads a state variable or anything else that is no name, or has
/// an effect. A name `body` binds may be that of a state variable, as in an
/// extended module that does not know the variable.
fn names_read(
    body: &Expr,
    params: &[Arc<str>],
    instances: InstanceOperators,
) -> Option<BTreeSet<Arc<str>>> {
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
            vars.is_none_or(|vars| vars.contains(name))
        };
        visit_subexpressions(body, &|e| match node_read(e) {
            NodeRead::Nothing => false,
            NodeRead::Name(name) => reads_state(name),
            NodeRead::OldValue => reads_state(&Arc::from(OLD_VALUE)),
            NodeRead::Operator(name) => {
                called.borrow_mut().insert(name.clone());
                false
            }
            NodeRead::InstanceOperator(instance, op) => match instances {
                InstanceOperators::Vary => true,
                InstanceOperators::Followed => match resolved_operator(instance, op) {
                    Some(key) => {
                        called.borrow_mut().insert(key);
                        false
                    }
                    None => true,
                },
            },
            NodeRead::Varies => true,
        })
    });
    let names = read.into_inner().into_iter().chain(called.into_inner());
    (!varies).then(|| names.filter(|name| !params.contains(name)).collect())
}

/// Whether what an operator of an instance reads is looked for, or taken to vary.
#[derive(Clone, Copy)]
enum InstanceOperators {
    Followed,
    Vary,
}

/// The key of the operator `op` of the resolved `instance` among its definitions, which
/// stay the same for the run. `None` for an instance with parameters, whose definitions
/// are made at each call.
fn resolved_operator(instance: &Expr, op: &Arc<str>) -> Option<Arc<str>> {
    match instance {
        Expr::Var(_) => instance_operator(instance, op)
            .map(|(key, _)| key)
            .filter(|key| definition(&Definitions::new(), key).is_some()),
        _ => None,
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
    /// An operator of an instance.
    InstanceOperator(&'a Expr, &'a Arc<str>),
    /// The state or the run; or the node has an effect.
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
        Expr::QualifiedCall(instance, op, _) => NodeRead::InstanceOperator(instance, op),
        Expr::Prime(_)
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
    use crate::lazy_value::take_undecided;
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
    fn an_expression_that_reads_the_state_is_evaluated_in_every_state() {
        let defs = Definitions::from([(name("S"), definition(var("x")))]);
        let states = [("x", 1), ("x", 1), ("x", 1), ("x", 2)];
        for read in ["x", "S"] {
            assert_eq!(
                evaluations(&powerset(var(read)), &defs, &states),
                ints(&[1, 2, 3, 4]),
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
            let defs = Definitions::new();
            let _run = keep_constant_expressions([], &defs);
            (BUILDS.note)(first.clone(), 5);
            assert!((BUILDS.known)(first, 5));
            assert!(!(BUILDS.known)(second, 5));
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
            evaluate(&left, 2);
            assert_eq!(held(), (1, 1));
            evaluate(&right, 2);
            assert_eq!(held(), (0, 0));
        });
    }

    /// What `DOMAIN` remembers of the function `g == {n, Op}` it built with `n` and the
    /// definition of `Op`, in a new allocation each time as for a `LET`.
    struct Builds {
        note: fn(Value, i64) -> bool,
        known: fn(Value, i64) -> bool,
    }

    const BUILDS: Builds = Builds {
        note: |n, op| {
            with_built_function(n, op, |g, env, defs| {
                build_and_note(&name("g"), g, env, defs, |_| Ok(Value::Int(0))).is_ok()
            })
        },
        known: |n, op| {
            with_built_function(n, op, |g, env, defs| was_built(&name("g"), g, env, defs))
        },
    };

    fn with_built_function(
        n: Value,
        op: i64,
        run: impl FnOnce(&Arc<Expr>, &mut Env, &Definitions) -> bool,
    ) -> bool {
        let defs = Definitions::from([(name("Op"), definition(Expr::Lit(Value::Int(op))))]);
        let mut env = Env::new();
        env.insert(name("n"), n);
        let function = Arc::new(Expr::SetEnum(vec![var("n"), var("Op")]));
        with_state_vars(&[], || run(&function, &mut env, &defs))
    }

    #[test]
    fn a_built_function_is_known_wherever_it_is_built_from_the_same() {
        let defs = Definitions::new();
        let _run = keep_constant_expressions([], &defs);
        assert!(!(BUILDS.known)(Value::Int(1), 5));
        (BUILDS.note)(Value::Int(1), 5);
        (BUILDS.note)(Value::Int(2), 5);
        assert!((BUILDS.known)(Value::Int(1), 5));
        assert!((BUILDS.known)(Value::Int(2), 5));
        assert!(!(BUILDS.known)(Value::Int(3), 5), "another value read");
        assert!(!(BUILDS.known)(Value::Int(1), 6), "another definition used");
        (BUILDS.note)(zero_to_100(), 5);
        assert!((BUILDS.known)(zero_to_100(), 5), "an equal set built again");
    }

    #[test]
    fn a_function_whose_build_failed_or_ignored_a_mismatch_is_not_known() {
        let defs = Definitions::new();
        let _run = keep_constant_expressions([], &defs);
        with_built_function(Value::Int(1), 5, |g, env, defs| {
            build_and_note(&name("g"), g, env, defs, |_| {
                Err(EvalError::domain_error("fails"))
            })
            .is_ok()
        });
        assert!(!(BUILDS.known)(Value::Int(1), 5));
        let leniently = |run: fn(Value, i64) -> bool| {
            with_on_mismatch(OnMismatch::False, || run(Value::Int(1), 5))
        };
        leniently(BUILDS.note);
        assert!(leniently(BUILDS.known));
        assert!(!(BUILDS.known)(Value::Int(1), 5));
        (BUILDS.note)(Value::Int(1), 5);
        assert!((BUILDS.known)(Value::Int(1), 5));
        assert!(leniently(BUILDS.known));
    }

    /// A cycle through 200 small values, or through 4 large ones, finds each again.
    #[test]
    fn many_small_and_a_few_large_values_a_function_was_built_from_are_held() {
        let defs = Definitions::new();
        let _run = keep_constant_expressions([], &defs);
        let up_to = |last: i64| Value::set((0..last).map(Value::Int).collect());
        for small in 1..=200 {
            (BUILDS.note)(Value::Int(small), 5);
        }
        for last in [1000, 2000, 3000, 4000, 5000] {
            (BUILDS.note)(up_to(last), 5);
        }
        assert!((1..=200).all(|small| (BUILDS.known)(Value::Int(small), 5)));
        let large = [1000, 2000, 3000, 4000, 5000].map(|last| (BUILDS.known)(up_to(last), 5));
        assert_eq!(large, [false, true, true, true, true]);
    }

    /// How often `expr` was evaluated for `uses` uses of it, with `Nat` bound.
    fn evaluations_with_nat(expr: &Expr, defs: &Definitions, uses: usize) -> usize {
        let count = Cell::new(0);
        let mut env = Env::new();
        crate::stdlib::load_module("Naturals", &mut env);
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
    fn a_value_found_by_enumerating_nat_is_not_kept() {
        let defs = Definitions::from([(name("S"), definition(those_in(var("Nat"))))]);
        for (expr, evaluations) in [
            (those_in(up_to(9)), 2),
            (those_in(var("Nat")), 4),
            (above(var("S")), 4),
            (above(var("Nat")), 2),
        ] {
            assert_eq!(
                evaluations_with_nat(&expr, &defs, 4),
                evaluations,
                "{expr:?}"
            );
        }
    }

    #[test]
    fn a_function_whose_values_enumerate_nat_is_not_kept() {
        let defs = Definitions::from([
            (name("F"), definition(least_above_five(up_to(9)))),
            (name("G"), definition(least_above_five(var("Nat")))),
        ]);
        assert_eq!(evaluations_with_nat(&at_one("F"), &defs, 4), 2);
        assert_eq!(evaluations_with_nat(&at_one("G"), &defs, 4), 4);
    }

    #[test]
    fn reusing_a_value_of_a_function_repeats_its_enumerations() {
        let defs = Definitions::from([(name("G"), definition(least_above_five(var("Nat"))))]);
        let mut env = Env::new();
        crate::stdlib::load_module("Naturals", &mut env);
        crate::eval::recursive::with_function(&name("G"), &defs, || {
            for _ in 0..2 {
                let before = enumerations_ever();
                crate::eval::core::eval(&at_one("G"), &mut env, &defs).unwrap();
                assert_ne!(enumerations_ever(), before);
            }
        });
    }
}
