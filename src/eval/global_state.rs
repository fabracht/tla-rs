use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::time::Instant;

use super::{Definitions, ParameterizedInstances, ResolvedInstances};
use crate::ast::{Env, Expr, State, TlcExtOperator, Value};
use crate::eval::EvalError;
use crate::lazy_value::{LevelRead, TracePosition};
use crate::refinement::AbstractState;

/// What [`eval_with_context`](super::eval_with_context) needs to evaluate `ENABLED`:
/// the state variables, whose current values it reads from the environment.
#[derive(Clone)]
pub struct EvalContext {
    pub state_vars: Vec<Arc<str>>,
}

#[cfg(feature = "profiling")]
#[derive(Debug, Clone, Default)]
pub struct ProfilingStats {
    pub eval_calls: u64,
    pub next_states_time_ns: u128,
    pub next_states_calls: u64,
    pub enumerate_next_time_ns: u128,
    pub enumerate_next_calls: u64,
    pub infer_candidates_time_ns: u128,
    pub infer_candidates_calls: u64,
    pub init_states_time_ns: u128,
    pub init_states_calls: u64,
}

#[cfg(feature = "profiling")]
impl ProfilingStats {
    pub const fn new() -> Self {
        Self {
            eval_calls: 0,
            next_states_time_ns: 0,
            next_states_calls: 0,
            enumerate_next_time_ns: 0,
            enumerate_next_calls: 0,
            infer_candidates_time_ns: 0,
            infer_candidates_calls: 0,
            init_states_time_ns: 0,
            init_states_calls: 0,
        }
    }
}

/// How long a search has run. The clock is read when a spec asks for it, not in every state.
#[derive(Debug, Clone, Copy)]
pub enum RunTime {
    Seconds(i64),
    Since(Instant),
}

impl RunTime {
    pub(super) fn seconds(self) -> i64 {
        match self {
            RunTime::Seconds(seconds) => seconds,
            RunTime::Since(start) => start.elapsed().as_secs() as i64,
        }
    }
}

impl Default for RunTime {
    fn default() -> Self {
        RunTime::Seconds(0)
    }
}

#[derive(Debug, Clone, Default)]
pub struct CheckerStats {
    pub distinct: i64,
    pub level: i64,
    pub diameter: i64,
    pub queue: i64,
    pub duration: RunTime,
    pub generated: i64,
}

impl CheckerStats {
    pub const fn new() -> Self {
        Self {
            distinct: 0,
            level: 0,
            diameter: 1,
            queue: 0,
            duration: RunTime::Seconds(0),
            generated: 0,
        }
    }
}

thread_local! {
    pub(super) static RNG: RefCell<fastrand::Rng> = const { RefCell::new(fastrand::Rng::with_seed(0)) };
    /// The `TLCSet` registers, keyed by a nonnegative integer or an `"s:"` name.
    pub(super) static TLC_STATE: RefCell<BTreeMap<Value, Value>> = const { RefCell::new(BTreeMap::new()) };
    static INITIAL_STATES: Cell<i64> = const { Cell::new(0) };
    pub(super) static CHECKER_STATS: RefCell<CheckerStats> = const { RefCell::new(CheckerStats::new()) };
    /// How many levels [`at_next_level`] is ahead of the state that the step starts in.
    static LEVELS_AHEAD: Cell<i64> = const { Cell::new(0) };
    pub(super) static RESOLVED_INSTANCES: RefCell<ResolvedInstances> = const { RefCell::new(BTreeMap::new()) };
    pub(super) static PARAMETERIZED_INSTANCES: RefCell<ParameterizedInstances> = const { RefCell::new(BTreeMap::new()) };
    /// [`written_instance_names`] of `PARAMETERIZED_INSTANCES`, until these change.
    static WRITTEN_INSTANCE_NAMES: RefCell<Option<BTreeMap<Arc<str>, Vec<Expr>>>> =
        const { RefCell::new(None) };
    /// The [`AbstractState`] of each non-parameterized `INSTANCE` alias's module — needed by
    /// refinement checking to detect a stutter over *all* of it, including the names left to
    /// the implicit same-name substitution rather than named in a `WITH` clause.
    pub(super) static RESOLVED_ABSTRACT_STATES: RefCell<BTreeMap<Arc<str>, AbstractState>> = const { RefCell::new(BTreeMap::new()) };
    #[cfg(feature = "profiling")]
    pub(super) static PROFILING_STATS: RefCell<ProfilingStats> = const { RefCell::new(ProfilingStats::new()) };
}

thread_local! {
    static VARYING_INSTANCES: RefCell<BTreeSet<Arc<str>>> = const { RefCell::new(BTreeSet::new()) };
    static EFFECTS_SILENCED: Cell<bool> = const { Cell::new(false) };
    static EFFECTS_RUN: Cell<u64> = const { Cell::new(0) };
    static REGISTERS_SET: Cell<u64> = const { Cell::new(0) };
    static REGISTER_READS: Cell<u64> = const { Cell::new(0) };
    static STATS_READS: Cell<u64> = const { Cell::new(0) };
    static CONSTANT_VALUES: RefCell<BTreeMap<usize, (Arc<Expr>, ConstantValue)>> =
        const { RefCell::new(BTreeMap::new()) };
    static CONSTANTS_ARE_NAMED: Cell<bool> = const { Cell::new(false) };
    static ENUMERATIONS_REFUSED: Cell<u64> = const { Cell::new(0) };
    static WALKED_IN_ORDER: Cell<usize> = const { Cell::new(0) };
    static ACTION_SIDE_EFFECTS: Cell<(usize, bool)> = const { Cell::new((0, false)) };
    static ACTION_INFINITE_SETS: Cell<(usize, bool)> = const { Cell::new((0, false)) };
    static INITIAL_INFINITE_SETS: Cell<bool> = const { Cell::new(false) };
}

pub(crate) fn walked_in_order(action: &Expr) -> bool {
    WALKED_IN_ORDER.with(Cell::get) == std::ptr::from_ref(action) as usize
}

pub(crate) fn remember_walked_in_order(action: &Expr) {
    WALKED_IN_ORDER.with(|cell| cell.set(std::ptr::from_ref(action) as usize));
}

pub(crate) fn forget_walked_in_order() {
    WALKED_IN_ORDER.with(|cell| cell.set(0));
    ACTION_SIDE_EFFECTS.set((0, false));
    ACTION_INFINITE_SETS.set((0, false));
    INITIAL_INFINITE_SETS.set(false);
    CONSTANT_VALUES.with_borrow_mut(BTreeMap::clear);
}

/// Records whether the parser left the uses of constant definitions in actions as names, as it
/// does for a specification with a side effect.
pub fn set_constants_are_named(are_named: bool) {
    CONSTANTS_ARE_NAMED.with(|cell| cell.set(are_named));
}

pub(crate) fn constants_are_named() -> bool {
    CONSTANTS_ARE_NAMED.with(Cell::get)
}

/// What the walk of an action makes of the use of a definition without arguments.
#[derive(Clone, Copy)]
pub(crate) enum ConstantValue {
    Known(bool),
    SetsRegister,
    Varies,
}

/// What `evaluate` returns for the definition whose body is `body`, asked once per run.
pub(crate) fn constant_value(
    body: &Arc<Expr>,
    evaluate: impl FnOnce() -> ConstantValue,
) -> ConstantValue {
    let key = Arc::as_ptr(body) as usize;
    if let Some(value) = CONSTANT_VALUES.with_borrow(|values| values.get(&key).map(|(_, v)| *v)) {
        return value;
    }
    let value = evaluate();
    CONSTANT_VALUES.with_borrow_mut(|values| values.insert(key, (body.clone(), value)));
    value
}

/// Whether `action` can run a side effect, computed by `performs` once per run
/// for the action last asked about.
pub(crate) fn action_side_effects(action: &Expr, performs: impl FnOnce() -> bool) -> bool {
    ACTION_SIDE_EFFECTS.with(|cell| known_of_action(cell, action, performs))
}

/// Remembers for the run whether its initial predicate names an infinite set, which a state
/// can then hold.
pub(crate) fn remember_initial_infinite_sets(are_named: bool) {
    INITIAL_INFINITE_SETS.set(are_named);
}

/// Whether evaluating `action` can meet an infinite set: the initial predicate names one, or
/// `action` does, computed by `names` once per run for the action last asked about.
pub(crate) fn action_infinite_sets(action: &Expr, names: impl FnOnce() -> bool) -> bool {
    INITIAL_INFINITE_SETS.get()
        || ACTION_INFINITE_SETS.with(|cell| known_of_action(cell, action, names))
}

fn known_of_action(
    known: &Cell<(usize, bool)>,
    action: &Expr,
    compute: impl FnOnce() -> bool,
) -> bool {
    let key = std::ptr::from_ref(action) as usize;
    match known.get() {
        (cached, answer) if cached == key => answer,
        _ => {
            let answer = compute();
            known.set((key, answer));
            answer
        }
    }
}

pub(crate) fn note_register_read() {
    REGISTER_READS.with(|count| count.set(count.get().wrapping_add(1)));
}

pub(crate) fn note_stats_read() {
    STATS_READS.with(|count| count.set(count.get().wrapping_add(1)));
}

/// Notes that the elements of a set were asked for and it cannot be enumerated.
pub(crate) fn note_enumeration_refused() {
    ENUMERATIONS_REFUSED.with(|count| count.set(count.get().wrapping_add(1)));
}

/// `body`, and whether it read a `TLCSet` register or the statistics of `TLCGet`, whose
/// values change during the search.
pub(crate) fn noting_search_reads<T>(body: impl FnOnce() -> T) -> (T, bool) {
    let reads = || (REGISTER_READS.with(Cell::get), STATS_READS.with(Cell::get));
    let before = reads();
    let result = body();
    (result, reads() != before)
}

#[derive(Clone, Copy)]
pub(crate) struct EffectsSeen {
    pub(crate) effect_run: bool,
    pub(crate) register_set: bool,
    pub(crate) register_read: bool,
    pub(crate) stats_read: bool,
    pub(crate) enumeration_refused: bool,
}

pub(crate) fn effects_silenced() -> bool {
    EFFECTS_SILENCED.with(Cell::get)
}

pub(crate) fn note_effect() {
    EFFECTS_RUN.with(|count| count.set(count.get().wrapping_add(1)));
}

pub(crate) fn note_register_set() {
    REGISTERS_SET.with(|count| count.set(count.get().wrapping_add(1)));
}

/// The registers that `TLCSet` has set.
pub(crate) fn registers() -> BTreeMap<Value, Value> {
    TLC_STATE.with(|state| state.borrow().clone())
}

pub(crate) fn set_registers(registers: BTreeMap<Value, Value>) {
    TLC_STATE.set(registers);
}

/// The registers of `TLCSet` and the state of `RandomElement`.
pub(crate) struct EffectState {
    registers: BTreeMap<Value, Value>,
    rng: fastrand::Rng,
}

impl EffectState {
    pub(crate) fn now() -> Self {
        Self {
            registers: registers(),
            rng: RNG.with(|rng| rng.borrow().clone()),
        }
    }

    pub(crate) fn restore(&self) {
        set_registers(self.registers.clone());
        RNG.with(|rng| rng.borrow_mut().clone_from(&self.rng));
    }
}

struct UndoEffects {
    silenced_outside: bool,
    state: EffectState,
}

impl Drop for UndoEffects {
    fn drop(&mut self) {
        EFFECTS_SILENCED.with(|cell| cell.set(self.silenced_outside));
        self.state.restore();
    }
}

pub(crate) fn without_effects<T>(body: impl FnOnce() -> T) -> (T, EffectsSeen) {
    let undo = UndoEffects {
        silenced_outside: EFFECTS_SILENCED.with(|cell| cell.replace(true)),
        state: EffectState::now(),
    };
    let effects_before = EFFECTS_RUN.with(Cell::get);
    let sets_before = REGISTERS_SET.with(Cell::get);
    let reads_before = REGISTER_READS.with(Cell::get);
    let stats_reads_before = STATS_READS.with(Cell::get);
    let refused_before = ENUMERATIONS_REFUSED.with(Cell::get);
    let result = body();
    let seen = EffectsSeen {
        effect_run: EFFECTS_RUN.with(Cell::get) != effects_before,
        register_set: REGISTERS_SET.with(Cell::get) != sets_before,
        register_read: REGISTER_READS.with(Cell::get) != reads_before,
        stats_read: STATS_READS.with(Cell::get) != stats_reads_before,
        enumeration_refused: ENUMERATIONS_REFUSED.with(Cell::get) != refused_before,
    };
    drop(undo);
    (result, seen)
}

thread_local! {
    static STATE_VARS: RefCell<Option<Vec<Arc<str>>>> = const { RefCell::new(None) };
}

struct RestoreStateVars(Option<Vec<Arc<str>>>);

impl Drop for RestoreStateVars {
    fn drop(&mut self) {
        let previous = self.0.take();
        STATE_VARS.with(|cell| *cell.borrow_mut() = previous);
    }
}

/// Runs `body` with the spec's state variables `vars` known to the evaluator.
/// `ENABLED A` needs them to read the current state from the environment it is
/// evaluated in, and `Op'` to evaluate `Op` in the next state.
pub(crate) fn with_state_vars<T>(vars: &[Arc<str>], body: impl FnOnce() -> T) -> T {
    if STATE_VARS.with(|cell| cell.borrow().as_deref() == Some(vars)) {
        return body();
    }
    let restore = RestoreStateVars(STATE_VARS.with(|cell| cell.replace(Some(vars.to_vec()))));
    let result = body();
    drop(restore);
    result
}

/// `read` of the state variables in scope inside [`with_state_vars`], without
/// copying them.
pub(crate) fn with_state_vars_in_scope<T>(read: impl FnOnce(Option<&[Arc<str>]>) -> T) -> T {
    STATE_VARS.with(|cell| read(cell.borrow().as_deref()))
}

thread_local! {
    static ENABLED_IN_RUN: Cell<bool> = const { Cell::new(true) };
}

/// Whether an evaluation on this thread may meet an `ENABLED`: false only inside
/// [`with_enabled_in_run`] for a check whose spec and checker options (state and
/// action constraints, view, symmetry) have none, so an expression evaluated
/// outside a check (a scenario step, a REPL hypothesis) always counts.
pub(crate) fn enabled_in_run() -> bool {
    ENABLED_IN_RUN.with(Cell::get)
}

/// `check` run with [`enabled_in_run`] set to `mentions_enabled`
/// ([`spec_mentions_enabled`] of the checked spec); true again afterwards, also on
/// a panic.
pub(crate) fn with_enabled_in_run<T>(mentions_enabled: bool, check: impl FnOnce() -> T) -> T {
    ENABLED_IN_RUN.with(|cell| cell.set(mentions_enabled));
    let scope = EnabledInRun;
    let result = check();
    drop(scope);
    result
}

/// Restores [`enabled_in_run`] to true when dropped.
struct EnabledInRun;

impl Drop for EnabledInRun {
    fn drop(&mut self) {
        ENABLED_IN_RUN.with(|cell| cell.set(true));
    }
}

/// Whether `spec`, its definitions `defs` or the run's instances hold an `ENABLED`
/// or a fairness condition, which checking reads through `ENABLED`.
pub(crate) fn spec_mentions_enabled(spec: &crate::ast::Spec, defs: &Definitions) -> bool {
    let found = super::ast_utils::mentions_enabled;
    let formulas = spec
        .init
        .iter()
        .chain(&spec.next)
        .chain(&spec.invariants)
        .chain(&spec.assumes)
        .chain(&spec.temporal_assumptions)
        .chain(
            spec.liveness_properties
                .iter()
                .map(|property| &property.formula),
        )
        .chain(
            spec.safety_properties
                .iter()
                .map(|property| match property {
                    crate::ast::SafetyProperty::Init { predicate, .. } => predicate,
                    crate::ast::SafetyProperty::Action { formula, .. } => formula,
                }),
        );
    let in_instances = RESOLVED_INSTANCES.with(|instances| {
        instances
            .borrow()
            .values()
            .any(|instance_defs| instance_defs.values().any(|(_, body)| found(body)))
    }) || PARAMETERIZED_INSTANCES.with(|instances| {
        instances.borrow().values().any(|instance| {
            instance.module_defs.values().any(|(_, body)| found(body))
                || instance.substitutions.iter().any(|(_, expr)| found(expr))
        })
    });
    !spec.fairness.is_empty()
        || !spec.quantified_fairness.is_empty()
        || defs.values().any(|(_, body)| found(body))
        || formulas.into_iter().any(found)
        || in_instances
}

/// Whether the run has an instance, static or parameterized.
pub(crate) fn instances_loaded() -> bool {
    RESOLVED_INSTANCES.with(|instances| !instances.borrow().is_empty())
        || PARAMETERIZED_INSTANCES.with(|instances| !instances.borrow().is_empty())
}

pub(crate) fn state_vars_in_scope() -> Option<Vec<Arc<str>>> {
    STATE_VARS.with(|cell| cell.borrow().clone())
}

/// Whether `name` is known not to be a state variable, inside [`with_state_vars`]:
/// priming it leaves its value unchanged, as for a bound variable or a constant.
pub(crate) fn is_rigid_name(name: &Arc<str>) -> bool {
    STATE_VARS.with(|cell| {
        cell.borrow()
            .as_ref()
            .is_some_and(|vars| !vars.contains(name))
    })
}

thread_local! {
    static VALUE_BOUND_NAMES: RefCell<Vec<Arc<str>>> = const { RefCell::new(Vec::new()) };
}

struct PopValueBoundName;

impl Drop for PopValueBoundName {
    fn drop(&mut self) {
        VALUE_BOUND_NAMES.with(|names| names.borrow_mut().pop());
    }
}

pub(crate) fn with_value_bound_name<T>(name: &Arc<str>, body: impl FnOnce() -> T) -> T {
    VALUE_BOUND_NAMES.with(|names| names.borrow_mut().push(name.clone()));
    let pop = PopValueBoundName;
    let result = body();
    drop(pop);
    result
}

pub(crate) fn is_value_bound_name(name: &Arc<str>) -> bool {
    VALUE_BOUND_NAMES.with(|names| names.borrow().contains(name))
}

thread_local! {
    static DEFERRED_ERRORS: RefCell<Vec<(Arc<str>, EvalError)>> = const { RefCell::new(Vec::new()) };
    static DEFERRED_ERRORS_MADE: Cell<u64> = const { Cell::new(0) };
}

const DEFERRED_ERROR_MARK: &str = "$failed";

/// A name derived from `base` that no other deferred error and no source
/// identifier has, since a source identifier cannot contain `$`.
pub(crate) fn deferred_error_name(base: &str) -> Arc<str> {
    let made = DEFERRED_ERRORS_MADE.with(|made| {
        let next = made.get().wrapping_add(1);
        made.set(next);
        next
    });
    Arc::from(format!("{base}{DEFERRED_ERROR_MARK}{made}"))
}

struct TruncateDeferredErrors(usize);

impl Drop for TruncateDeferredErrors {
    fn drop(&mut self) {
        DEFERRED_ERRORS.with(|errors| errors.borrow_mut().truncate(self.0));
    }
}

/// `body` run with each error of `errors` held under its name, which then
/// evaluates to that error ([`deferred_error`]), so an operator argument or a
/// `LET` definition that failed is an error only where `body` uses it, as in TLC.
pub(crate) fn with_deferred_errors<T>(
    errors: Vec<(Arc<str>, EvalError)>,
    body: impl FnOnce() -> T,
) -> T {
    if errors.is_empty() {
        return body();
    }
    let held = DEFERRED_ERRORS.with(|held| {
        let mut held = held.borrow_mut();
        let len = held.len();
        held.extend(errors);
        len
    });
    let truncate = TruncateDeferredErrors(held);
    let result = body();
    drop(truncate);
    result
}

/// The error held under `name` by an enclosing [`with_deferred_errors`].
pub(crate) fn deferred_error(name: &str) -> Option<EvalError> {
    DEFERRED_ERRORS.with(|errors| {
        errors
            .borrow()
            .iter()
            .rev()
            .find(|(held, _)| held.as_ref() == name)
            .map(|(_, error)| error.clone())
    })
}

thread_local! {
    static CHECKS_DEADLOCK: Cell<bool> = const { Cell::new(true) };
}

/// Sets whether the run checks for deadlock, as `TLCGet("config").deadlock`
/// reports it: `checker::prepare_spec` sets it for every run it prepares.
pub(crate) fn set_checks_deadlock(on: bool) {
    CHECKS_DEADLOCK.with(|c| c.set(on));
}

/// How many initial states the search has generated, equal ones and those outside the
/// `CONSTRAINT` included, for `TLCGet("stats")`.
pub fn set_initial_states(count: usize) {
    INITIAL_STATES.with(|c| c.set(count as i64));
}

/// The value of `TLCGet("stats")` in TLC's breadth-first mode with one worker.
pub(super) fn tlc_stats_record(stats: &CheckerStats) -> Value {
    let fields = [
        ("diameter", stats.diameter),
        ("distinct", stats.distinct),
        ("duration", stats.duration.seconds()),
        ("generated", stats.generated),
        ("initial", INITIAL_STATES.with(|c| c.get())),
        ("queue", stats.queue),
        ("worker", 0),
    ];
    Value::record(
        fields
            .into_iter()
            .map(|(name, count)| (Arc::from(name), Value::Int(count)))
            .collect(),
    )
}

/// `TLCGet("config")`: the fields of TLC's record that do not depend on its
/// installation or run (`install`, `seed` and `fingerprint` are left out), for
/// tla-rs's single-worker breadth-first search.
pub(crate) fn tlc_config_record() -> Value {
    Value::record(BTreeMap::from([
        (Arc::from("mode"), Value::Str(Arc::from("bfs"))),
        (Arc::from("worker"), Value::Int(1)),
        (
            Arc::from("deadlock"),
            Value::Bool(CHECKS_DEADLOCK.with(|c| c.get())),
        ),
    ]))
}

/// Maximum sizes for the eager set-enumeration operators that would otherwise
/// blow up. Configurable so a spec that legitimately needs a larger powerset,
/// permutation set, or sub-bag enumeration can raise them.
#[derive(Clone, Copy)]
pub struct EnumCaps {
    pub powerset: usize,
    pub permutations: usize,
    pub subbag: usize,
}

impl Default for EnumCaps {
    fn default() -> Self {
        Self {
            powerset: 20,
            permutations: 10,
            subbag: 20,
        }
    }
}

thread_local! {
    static ENUM_CAPS: Cell<EnumCaps> = const {
        Cell::new(EnumCaps {
            powerset: 20,
            permutations: 10,
            subbag: 20,
        })
    };
}

pub fn set_enum_caps(caps: EnumCaps) {
    ENUM_CAPS.with(|c| c.set(caps));
}

pub fn enum_caps() -> EnumCaps {
    ENUM_CAPS.with(Cell::get)
}

pub fn set_random_seed(seed: u64) {
    RNG.with(|rng| *rng.borrow_mut() = fastrand::Rng::with_seed(seed));
    super::random_constants::set_seed(seed);
}

pub fn reset_tlc_state() {
    TLC_STATE.with(|state| state.borrow_mut().clear());
    update_checker_stats(CheckerStats::new());
    set_initial_states(0);
    super::random_constants::forget();
    crate::lazy_value::take_undecided();
}

pub fn update_checker_stats(stats: CheckerStats) {
    CHECKER_STATS.with(|s| *s.borrow_mut() = stats);
}

pub fn set_checker_level(level: i64) {
    CHECKER_STATS.with(|s| s.borrow_mut().level = level);
}

/// `evaluate` where `TLCGet("level")` is `level`.
pub(crate) fn at_level<T>(level: i64, evaluate: impl FnOnce() -> T) -> T {
    let outside = CHECKER_STATS.with(|stats| stats.borrow().level);
    set_checker_level(level);
    let result = evaluate();
    set_checker_level(outside);
    result
}

/// `evaluate` in the next state, whose level `TLCGet("level")` is there.
pub(crate) fn at_next_level<T>(evaluate: impl FnOnce() -> T) -> T {
    let level = CHECKER_STATS.with(|stats| stats.borrow().level);
    let ahead = LEVELS_AHEAD.get();
    LEVELS_AHEAD.set(ahead + 1);
    let result = at_level(level + 1, evaluate);
    LEVELS_AHEAD.set(ahead);
    result
}

/// The level that `TLCGet("level")` has here.
pub(super) fn level_read() -> LevelRead {
    LevelRead {
        level: CHECKER_STATS.with(|stats| stats.borrow().level),
        ahead: LEVELS_AHEAD.get(),
    }
}

/// `evaluate` with the level that [`level_read`] gave.
pub(super) fn at_level_read<T>(read: LevelRead, evaluate: impl FnOnce() -> T) -> T {
    let ahead = LEVELS_AHEAD.replace(read.ahead);
    let result = at_level(read.level, evaluate);
    LEVELS_AHEAD.set(ahead);
    result
}

/// Whether [`at_next_level`] evaluates what this is asked in.
pub(super) fn is_in_next_state() -> bool {
    LEVELS_AHEAD.get() > 0
}

/// `evaluate` for the value of a constant that the cfg replaces. It has the level and the `Trace`
/// of the state that a step starts in on both sides of the step, since a constant is the same in all states.
pub(super) fn at_level_of_constants<T>(evaluate: impl FnOnce() -> T) -> T {
    let ahead = LEVELS_AHEAD.replace(0);
    if ahead == 0 {
        return evaluate();
    }
    let level = CHECKER_STATS.with(|stats| stats.borrow().level);
    let outside = end_trace_at_step_start(true);
    let result = at_level(level - ahead, evaluate);
    end_trace_at_step_start(outside);
    LEVELS_AHEAD.set(ahead);
    result
}

pub fn set_resolved_instances(instances: ResolvedInstances) {
    super::constant_expressions::forget_constant_expressions();
    super::operator_calls::forget_calls();
    RESOLVED_INSTANCES.with(|inst| *inst.borrow_mut() = instances);
}

thread_local! {
    static INSTANCES_BEING_COPIED: RefCell<BTreeSet<Arc<str>>> = const { RefCell::new(BTreeSet::new()) };
}

/// Adds the instance `copy` to those of the run, unless it is there: `resolved` or
/// `parameterized` of `alias`, whichever kind that is. A copy whose making asks for itself is
/// made once: two instances can name each other, as one that a module declares in a `LET`
/// takes the operators of that module for the names its own module leaves open.
pub(crate) fn copy_let_instance(
    alias: &str,
    copy: &Arc<str>,
    resolved: impl FnOnce(&Definitions) -> Definitions,
    parameterized: impl FnOnce(&super::ParameterizedInstance) -> super::ParameterizedInstance,
) {
    if !INSTANCES_BEING_COPIED.with(|copies| copies.borrow_mut().insert(copy.clone())) {
        return;
    }
    add_copy(alias, copy, resolved, parameterized);
    INSTANCES_BEING_COPIED.with(|copies| copies.borrow_mut().remove(copy));
}

/// Whether the instance `alias` is one of the run. Those of a property that is rewritten
/// before the run are not.
pub(crate) fn is_instance_of_run(alias: &str) -> bool {
    RESOLVED_INSTANCES.with(|instances| instances.borrow().contains_key(alias))
        || PARAMETERIZED_INSTANCES.with(|instances| instances.borrow().contains_key(alias))
}

fn add_copy(
    alias: &str,
    copy: &Arc<str>,
    resolved: impl FnOnce(&Definitions) -> Definitions,
    parameterized: impl FnOnce(&super::ParameterizedInstance) -> super::ParameterizedInstance,
) {
    let original = RESOLVED_INSTANCES.with(|instances| {
        let instances = instances.borrow();
        let is_new = !instances.contains_key(copy);
        is_new.then(|| instances.get(alias).cloned()).flatten()
    });
    if let Some(definitions) = original {
        let definitions = resolved(&definitions);
        RESOLVED_INSTANCES.with(|instances| {
            instances.borrow_mut().insert(copy.clone(), definitions);
        });
    }
    let original = PARAMETERIZED_INSTANCES.with(|instances| {
        let instances = instances.borrow();
        let is_new = !instances.contains_key(copy);
        is_new.then(|| instances.get(alias).cloned()).flatten()
    });
    if let Some(instance) = original {
        let instance = Arc::new(parameterized(&instance));
        WRITTEN_INSTANCE_NAMES.with(|names| {
            if let Some(names) = names.borrow_mut().as_mut() {
                add_written_names(names, &instance);
            }
        });
        PARAMETERIZED_INSTANCES.with(|instances| {
            instances.borrow_mut().insert(copy.clone(), instance);
        });
    }
}

/// The instance `alias` of the run, if it has parameters.
pub(super) fn parameterized_instance(alias: &str) -> Option<Arc<super::ParameterizedInstance>> {
    PARAMETERIZED_INSTANCES.with(|instances| instances.borrow().get(alias).cloned())
}

/// The instance that the `WITH` expression `with` of an instance's own `J` stands for.
fn instance_given(with: &Expr) -> &Expr {
    match with {
        Expr::Lambda(_, reference) => reference,
        other => other,
    }
}

/// `given` as the copy that `alias` is of it, if the run has that instance.
fn copy_named(alias: &str, given: &Expr) -> Option<Expr> {
    let (Expr::Var(base) | Expr::FnCall(base, _)) = given else {
        return None;
    };
    is_instance_of_run(base).then(|| crate::substitution::with_renames_of(alias, given.clone()))
}

/// The instance that the definitions of `module`, an instance with parameters, name `alias`:
/// one of its module is renamed there when the instance is given its arguments.
pub(super) fn instance_in(module: &str, alias: &str) -> Option<Expr> {
    let written = crate::substitution::instance_without_renames(alias);
    let instance = parameterized_instance(module)?;
    let mut given = instance.substitutions.iter();
    let (_, with) = given.find(|(target, _)| **target == *written)?;
    copy_named(alias, instance_given(with))
}

/// The instances that the definitions of any instance with parameters name `alias`.
pub(super) fn instances_named(alias: &Arc<str>) -> Vec<Expr> {
    let written = crate::substitution::instance_without_renames(alias);
    let named = WRITTEN_INSTANCE_NAMES.with(|names| {
        names
            .borrow_mut()
            .get_or_insert_with(written_instance_names)
            .get(written)
            .cloned()
    });
    named
        .into_iter()
        .flatten()
        .filter_map(|given| copy_named(alias, &given))
        .collect()
}

/// What each `WITH` target of the instances with parameters stands for, where that can be an
/// instance.
fn written_instance_names() -> BTreeMap<Arc<str>, Vec<Expr>> {
    let mut names = BTreeMap::new();
    PARAMETERIZED_INSTANCES.with(|instances| {
        for instance in instances.borrow().values() {
            add_written_names(&mut names, instance);
        }
    });
    names
}

fn add_written_names(
    names: &mut BTreeMap<Arc<str>, Vec<Expr>>,
    instance: &super::ParameterizedInstance,
) {
    for (target, with) in &instance.substitutions {
        let given = instance_given(with);
        if matches!(given, Expr::Var(_) | Expr::FnCall(..)) {
            names.entry(target.clone()).or_default().push(given.clone());
        }
    }
}

/// The definitions of the parameterized instance `alias` of the run for the arguments
/// `args`, if it takes as many. They can use copies of `LET` instances, which are added to
/// the instances of the run then.
pub(crate) fn parameterized_definitions(alias: &Arc<str>, args: Vec<Expr>) -> Option<Definitions> {
    let instance = PARAMETERIZED_INSTANCES
        .with(|instances| instances.borrow().get(alias).cloned())
        .filter(|instance| instance.params.len() == args.len())?;
    Some(super::resolve_parameterized_defs_symbolic(&instance, args))
}

/// The bodies of the operators of the instances of the run, each with the instance whose text
/// it is when that has parameters.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn definitions_of_instances() -> Vec<(Option<Arc<str>>, Arc<Expr>)> {
    let bodies = |module: Option<&Arc<str>>, definitions: &Definitions| -> Vec<_> {
        let bodies = definitions.values();
        bodies
            .map(|(_, body)| (module.cloned(), body.clone()))
            .collect()
    };
    let resolved: Vec<_> = RESOLVED_INSTANCES.with(|instances| {
        let instances = instances.borrow();
        instances
            .values()
            .flat_map(|definitions| bodies(None, definitions))
            .collect()
    });
    let parameterized: Vec<_> = PARAMETERIZED_INSTANCES.with(|instances| {
        let instances = instances.borrow();
        instances
            .iter()
            .flat_map(|(alias, instance)| bodies(Some(alias), &instance.module_defs))
            .collect()
    });
    resolved.into_iter().chain(parameterized).collect()
}

pub fn clear_resolved_instances() {
    super::constant_expressions::forget_constant_expressions();
    super::operator_calls::forget_calls();
    RESOLVED_INSTANCES.with(|inst| inst.borrow_mut().clear());
    PARAMETERIZED_INSTANCES.with(|inst| inst.borrow_mut().clear());
    WRITTEN_INSTANCE_NAMES.with(|names| *names.borrow_mut() = None);
    RESOLVED_ABSTRACT_STATES.with(|v| v.borrow_mut().clear());
    VARYING_INSTANCES.with(|varying| varying.borrow_mut().clear());
}

pub fn set_parameterized_instances(instances: ParameterizedInstances) {
    super::operator_calls::forget_calls();
    PARAMETERIZED_INSTANCES.with(|inst| *inst.borrow_mut() = instances);
    WRITTEN_INSTANCE_NAMES.with(|names| *names.borrow_mut() = None);
}

/// The instances of the run: those without parameters resolved, and the others as
/// the templates their arguments are substituted into.
pub(crate) fn loaded_instances() -> (ResolvedInstances, ParameterizedInstances) {
    (
        RESOLVED_INSTANCES.with(|instances| instances.borrow().clone()),
        PARAMETERIZED_INSTANCES.with(|instances| instances.borrow().clone()),
    )
}

/// Sets the instances that define something whose value can change during a search.
pub fn set_varying_instances(aliases: BTreeSet<Arc<str>>) {
    VARYING_INSTANCES.with(|varying| *varying.borrow_mut() = aliases);
}

pub(crate) fn is_varying_instance(alias: &str) -> bool {
    VARYING_INSTANCES.with(|varying| varying.borrow().contains(alias))
}

pub fn set_resolved_abstract_states(states: BTreeMap<Arc<str>, AbstractState>) {
    RESOLVED_ABSTRACT_STATES.with(|resolved| *resolved.borrow_mut() = states);
}

/// The names of the definitions without parameters resolved for a non-parameterized
/// `INSTANCE` alias, or `None` if the alias was not resolved. Lets refinement checking discover the
/// abstract module's `Init`/`Next` operators without re-loading the module.
pub fn resolved_instance_def_names(alias: &str) -> Option<Vec<Arc<str>>> {
    RESOLVED_INSTANCES.with(|inst| {
        inst.borrow().get(alias).map(|defs| {
            let named = defs.iter().filter(|(_, (params, _))| params.is_empty());
            named.map(|(name, _)| name.clone()).collect()
        })
    })
}

/// The definitions resolved for a non-parameterized `INSTANCE` alias, or `None`
/// if the alias was not resolved.
pub fn resolved_instance_definitions(alias: &str) -> Option<super::Definitions> {
    RESOLVED_INSTANCES.with(|inst| inst.borrow().get(alias).cloned())
}

/// The [`AbstractState`] of a non-parameterized `INSTANCE` alias's module, or `None` if the
/// alias was not resolved.
pub fn resolved_abstract_state(alias: &str) -> Option<AbstractState> {
    RESOLVED_ABSTRACT_STATES.with(|resolved| resolved.borrow().get(alias).cloned())
}

#[cfg(feature = "profiling")]
pub fn reset_profiling_stats() {
    PROFILING_STATS.with(|s| *s.borrow_mut() = ProfilingStats::new());
}

#[cfg(feature = "profiling")]
pub fn get_profiling_stats() -> ProfilingStats {
    PROFILING_STATS.with(|s| s.borrow().clone())
}

#[cfg(feature = "profiling")]
pub fn report_profiling_stats() {
    let stats = get_profiling_stats();
    let next_states_ms = stats.next_states_time_ns / 1_000_000;
    let enumerate_ms = stats.enumerate_next_time_ns / 1_000_000;
    let infer_ms = stats.infer_candidates_time_ns / 1_000_000;
    let init_ms = stats.init_states_time_ns / 1_000_000;

    eprintln!("=== Profiling Stats ===");
    eprintln!("eval:             {:>12} calls", stats.eval_calls);
    eprintln!(
        "init_states:      {:>8}ms ({} calls, {:.2}µs/call)",
        init_ms,
        stats.init_states_calls,
        if stats.init_states_calls > 0 {
            stats.init_states_time_ns as f64 / stats.init_states_calls as f64 / 1000.0
        } else {
            0.0
        }
    );
    eprintln!(
        "next_states:      {:>8}ms ({} calls, {:.2}µs/call)",
        next_states_ms,
        stats.next_states_calls,
        if stats.next_states_calls > 0 {
            stats.next_states_time_ns as f64 / stats.next_states_calls as f64 / 1000.0
        } else {
            0.0
        }
    );
    eprintln!(
        "enumerate_next:   {:>8}ms ({} calls, {:.2}µs/call)",
        enumerate_ms,
        stats.enumerate_next_calls,
        if stats.enumerate_next_calls > 0 {
            stats.enumerate_next_time_ns as f64 / stats.enumerate_next_calls as f64 / 1000.0
        } else {
            0.0
        }
    );
    eprintln!(
        "infer_candidates: {:>8}ms ({} calls, {:.2}µs/call)",
        infer_ms,
        stats.infer_candidates_calls,
        if stats.infer_candidates_calls > 0 {
            stats.infer_candidates_time_ns as f64 / stats.infer_candidates_calls as f64 / 1000.0
        } else {
            0.0
        }
    );
    eprintln!("=======================");
}

/// The states the search stored so far, each with the state it was first reached
/// from, from which `TLCExt!Trace` builds the path to the state being evaluated
/// only when it is read. `Trace` is the path to `current` when `at_successor`
/// (the environment holds a successor of `current`), and the path to the state
/// `current` was reached from otherwise (the environment holds `current`), followed
/// by the states left for a next state (`Op'`) and the state the environment
/// holds. Under `SYMMETRY` nothing is stored and `Trace` fails.
struct TracePath {
    vars: Vec<Arc<str>>,
    states: Vec<State>,
    parents: Vec<Option<usize>>,
    position: TracePosition,
    symmetric: bool,
}

impl TracePath {
    fn last_before_current(&self) -> Option<usize> {
        match self.position.at_successor {
            true => self.position.current,
            false => self
                .position
                .current
                .and_then(|current| self.parents.get(current).copied().flatten()),
        }
    }

    fn path_to(&self, last: Option<usize>) -> Vec<&State> {
        let mut path: Vec<&State> =
            std::iter::successors(last, |&index| self.parents.get(index).copied().flatten())
                .filter_map(|index| self.states.get(index))
                .collect();
        path.reverse();
        path
    }
}

thread_local! {
    static TRACE_PATH: RefCell<Option<TracePath>> = const { RefCell::new(None) };
}

fn update_trace_path(update: impl FnOnce(&mut TracePath)) {
    TRACE_PATH.with(|cell| {
        if let Some(trace) = cell.borrow_mut().as_mut() {
            update(trace);
        }
    });
}

/// Keeps the states `Trace` reads known to the evaluator until it is dropped, which
/// gives back those of the search around it.
pub(crate) struct TraceTracking(Option<TracePath>);

impl TraceTracking {
    /// Stores `state`, the next state by index, first reached from `parent`.
    pub(crate) fn record(&self, state: &State, parent: Option<usize>) {
        update_trace_path(|trace| {
            if !trace.symmetric {
                trace.states.push(state.clone());
                trace.parents.push(parent);
            }
        });
    }

    /// Evaluates `Trace` at the stored state `index`.
    pub(crate) fn at_state(&self, index: usize) {
        evaluate_trace_at(index);
    }

    /// Evaluates `Trace` at a successor of the current state when
    /// `at_successor`, at the current state itself otherwise.
    pub(crate) fn at_successor(&self, at_successor: bool) {
        update_trace_path(|trace| trace.position.at_successor = at_successor);
    }
}

impl Drop for TraceTracking {
    fn drop(&mut self) {
        let enclosing = self.0.take();
        TRACE_PATH.with(|cell| *cell.borrow_mut() = enclosing);
    }
}

/// Evaluates `Trace` at the stored state `index`, when `Trace` is tracked.
pub(crate) fn evaluate_trace_at(index: usize) {
    update_trace_path(|trace| {
        trace.position.current = Some(index);
        trace.position.at_successor = false;
    });
}

/// Starts tracking the states `Trace` reads for a spec with variables `vars`, with
/// no state before the current one, as when evaluating an initial state. When
/// `symmetric`, `Trace` fails instead: the search evaluates the representative
/// of each state, so no path both starts in an initial state and ends there.
pub(crate) fn track_trace(vars: &[Arc<str>], symmetric: bool) -> TraceTracking {
    let trace = TracePath {
        vars: vars.to_vec(),
        states: Vec::new(),
        parents: Vec::new(),
        position: TracePosition::default(),
        symmetric,
    };
    TraceTracking(TRACE_PATH.with(|cell| cell.borrow_mut().replace(trace)))
}

/// Whether the spec loads `TLCExt`, through `EXTENDS` or `INSTANCE` at any depth:
/// one of `defs`, or of an instance's definitions, is its native `Trace`.
pub(crate) fn loads_tlcext(defs: &Definitions) -> bool {
    let defines_trace = |defs: &Definitions| {
        defs.values()
            .any(|(_, body)| matches!(body.as_ref(), Expr::TLCExt(TlcExtOperator::Trace, _)))
    };
    defines_trace(defs)
        || RESOLVED_INSTANCES.with(|instances| instances.borrow().values().any(defines_trace))
        || PARAMETERIZED_INSTANCES.with(|instances| {
            instances
                .borrow()
                .values()
                .any(|instance| defines_trace(&instance.module_defs))
        })
}

/// The definitions of each instance of the run, those of one with parameters as written.
pub(crate) fn instance_definitions() -> Vec<Definitions> {
    let resolved: Vec<Definitions> =
        RESOLVED_INSTANCES.with(|instances| instances.borrow().values().cloned().collect());
    PARAMETERIZED_INSTANCES.with(|instances| {
        let instances = instances.borrow();
        let parameterized = instances
            .values()
            .map(|instance| instance.module_defs.clone());
        resolved.into_iter().chain(parameterized).collect()
    })
}

/// Whether a definition or a `WITH` expression of a parameterized instance `is_found`.
pub(crate) fn any_in_parameterized_instances(is_found: &dyn Fn(&Expr) -> bool) -> bool {
    PARAMETERIZED_INSTANCES.with(|instances| {
        instances.borrow().values().any(|instance| {
            let mut bodies = instance.module_defs.values().map(|(_, body)| body.as_ref());
            bodies.any(is_found)
                || instance
                    .substitutions
                    .iter()
                    .any(|(_, with)| is_found(with))
        })
    })
}

/// Notes that the state `env` holds is left to evaluate an expression in its
/// next state, where `Trace` ends with that next state after it.
pub(crate) fn enter_next_state(env: &Env) {
    update_trace_path(|trace| {
        let left = trace
            .vars
            .iter()
            .filter_map(|var| env.get(var).cloned())
            .collect();
        trace.position.left_for_next_state.push(left);
    });
}

/// Returns from the next state [`enter_next_state`] entered.
pub(crate) fn leave_next_state() {
    update_trace_path(|trace| {
        trace.position.left_for_next_state.pop();
    });
}

/// `evaluate`, which reads the state after a step from the state that `env` holds: `Trace` ends
/// with both and `TLCGet("level")` is that of the later one.
pub(crate) fn after_step_from<T>(env: &Env, evaluate: impl FnOnce() -> T) -> T {
    enter_next_state(env);
    let result = at_next_level(evaluate);
    leave_next_state();
    result
}

/// Where `Trace` ends here, if it is tracked. A state counts as a successor of the one that it
/// was reached from, so that a trace has one position.
pub(super) fn trace_position() -> Option<TracePosition> {
    TRACE_PATH.with(|cell| {
        let trace = cell.borrow();
        let trace = trace.as_ref()?;
        Some(TracePosition {
            current: trace.last_before_current(),
            at_successor: true,
            ..trace.position.clone()
        })
    })
}

/// `evaluate` with `Trace` ending where it did at `position`.
pub(super) fn at_trace_position<T>(position: &TracePosition, evaluate: impl FnOnce() -> T) -> T {
    let mut outside = None;
    update_trace_path(|trace| {
        outside = Some(std::mem::replace(&mut trace.position, position.clone()));
    });
    let result = evaluate();
    if let Some(outside) = outside {
        update_trace_path(|trace| trace.position = outside);
    }
    result
}

/// Ends `Trace` with the state that the step starts in, or no longer, and gives what it was.
fn end_trace_at_step_start(at_step_start: bool) -> bool {
    let mut outside = false;
    update_trace_path(|trace| {
        outside = std::mem::replace(&mut trace.position.at_step_start, at_step_start);
    });
    outside
}

fn state_record(vars: &[Arc<str>], values: &[Value]) -> Value {
    Value::record(vars.iter().cloned().zip(values.iter().cloned()).collect())
}

/// `TLCExt!Trace`: the states from an initial state to the current one, each a
/// record of the variables, the current one read from `env`.
pub(crate) fn current_trace(env: &Env) -> Result<Value, EvalError> {
    TRACE_PATH.with(|cell| {
        let trace = cell.borrow();
        let Some(trace) = trace.as_ref() else {
            return Err(EvalError::domain_error(
                "TLCExt!Trace is only defined while model checking",
            ));
        };
        if trace.symmetric {
            return Err(EvalError::domain_error(
                "TLCExt!Trace cannot be used with SYMMETRY: tla-rs evaluates the symmetry \
                 representative, so the path would not be the behavior TLC reports",
            ));
        }
        let unassigned: Vec<&str> = trace
            .vars
            .iter()
            .filter(|var| env.get(var).is_none())
            .map(|var| var.as_ref())
            .collect();
        if !unassigned.is_empty() {
            return Err(EvalError::domain_error(format!(
                "In evaluating TLCExt!Trace, the state is not completely specified yet (variable{} {} undefined).",
                if unassigned.len() > 1 { "s" } else { "" },
                unassigned.join(",")
            )));
        }
        let current: Vec<Value> = trace
            .vars
            .iter()
            .filter_map(|var| env.get(var).cloned())
            .collect();
        let path = trace.path_to(trace.last_before_current());
        let shown = match trace.position.at_step_start {
            true => path.len() + 1,
            false => usize::MAX,
        };
        let records = path
            .into_iter()
            .map(|state| state_record(&trace.vars, &state.values))
            .chain(
                trace
                    .position
                    .left_for_next_state
                    .iter()
                    .map(|values| state_record(&trace.vars, values)),
            )
            .chain(std::iter::once(state_record(&trace.vars, &current)))
            .take(shown)
            .collect();
        Ok(Value::tuple(records))
    })
}

/// `TLCExt!TLCGetOrDefault(key, default)`: the value `TLCSet` stored in the
/// register `key`, or `default` when there is none or `key` names no register.
pub(crate) fn tlc_get_or_default(key: &Value, default: Value) -> Result<Value, EvalError> {
    match key {
        Value::Int(index) if *index < 0 => {
            return Err(EvalError::domain_error(format!(
                "TLCGetOrDefault: Index {index} out of bounds"
            )));
        }
        Value::Int(_) => {}
        Value::Str(name) if is_named_register(name) => {}
        _ => return Ok(default),
    }
    TLC_STATE.with(|registers| {
        note_register_read();
        Ok(registers.borrow().get(key).cloned().unwrap_or(default))
    })
}

/// Whether `TLCSet` and `TLCGet` take the string `key` as the name of a
/// register, as TLC does for a key that starts with `s:`.
pub(crate) fn is_named_register(key: &str) -> bool {
    key.starts_with("s:")
}
