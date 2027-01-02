//! Continuation-passing next-state generation, a port of TLC's `getNextStates`.
//!
//! Instead of inferring a candidate set per primed variable and filtering the
//! cross product (which can only ever *reject*, so any inference shortfall is a
//! silent false pass), this walks the next-state relation over a single partial
//! successor state. A primed variable is *bound* at the conjunct that assigns
//! it; `\/`, `\E`, `\in`, `IF`/`CASE` branch the recursion; a successor is
//! emitted only when the whole relation has been discharged with every variable
//! assigned. Dependencies like `b' = a' + 10` need no analysis when the assigning
//! conjunct precedes the dependent one: `a'` is already bound when `b'`'s conjunct
//! is reached. Conjuncts are evaluated in source order, as in TLC, so a read of a
//! variable before the conjunct that assigns it is an error, not a reordering.
//!
//! The default engine; the legacy candidate-inference engine remains available
//! for one release as an escape hatch (`TLA_ENGINE=inference`).

use std::borrow::Cow;
use std::cell::Cell;
use std::collections::BTreeSet;
use std::ops::ControlFlow;
use std::rc::Rc;
use std::sync::Arc;

use super::Definitions;
use super::ast_utils::{
    collect_disjuncts_with_labels, contains_prime_ref, infix_call, let_definition,
    refers_through_definitions, varies_in_run,
};
use super::compare::values_equal;
use super::core::{
    ArgumentVariables, STACK_GROWTH, STACK_RED_ZONE, UnchangedPart, eval, unchanged_parts,
    value_of_let_instance,
};
use super::enumerate::Generated;
use super::error::{EvalError, Result};
use super::expansions::{Expansion, NamedDisjunct, Part, part_of, with_resolved_instance};
use super::global_state::{ConstantValue, constant_value, constants_are_named, without_effects};
use super::helpers::{eval_bool, eval_elements, get_nested};
use super::search_reads::{after_replacement, within_replacement};
use super::state::env_to_next_state;
use crate::ast::{Env, Expr, Transition, Value};
use crate::eval::expr_references;
use crate::intern::primed_name;
use crate::substitution::{
    angle_action_step, applied, is_free_of_let_instances, is_read_by_instance, substitute_expr,
    uses_let_instance,
};

thread_local! {
    static USE_INFERENCE_ENGINE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static ALLOW_UNASSIGNED_STUTTER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Select the legacy candidate-inference engine instead of the default walker.
/// Retained for one release as an escape hatch (`TLA_ENGINE=inference`).
pub fn set_use_inference_engine(use_inference: bool) {
    USE_INFERENCE_ENGINE.with(|c| c.set(use_inference));
}

/// Whether the walker engine is selected. Default; the inference engine is opt-in.
pub(crate) fn walk_enabled() -> bool {
    !USE_INFERENCE_ENGINE.with(std::cell::Cell::get)
}

/// Opt into treating a variable an action leaves unassigned as an implicit
/// `UNCHANGED` (a stutter of that variable) instead of a hard error. Off by
/// default: an unassigned variable is a malformed action, as in TLC.
pub fn set_allow_unassigned_stutter(allow: bool) {
    ALLOW_UNASSIGNED_STUTTER.with(|c| c.set(allow));
}

fn allow_unassigned_stutter() -> bool {
    ALLOW_UNASSIGNED_STUTTER.with(std::cell::Cell::get)
}

/// Applies an engine/stutter selection to the current thread for as long as it is
/// held, restoring the previous values on drop. The selection lives in
/// thread-locals read throughout state generation; scoping it here keeps a run
/// that sets it (a `check()` call, say) from leaking that choice into a later
/// state generation on the same thread.
pub struct EngineOverride {
    prev_inference: bool,
    prev_stutter: bool,
}

impl EngineOverride {
    pub fn new(use_inference: bool, allow_stutter: bool) -> Self {
        let prev_inference = USE_INFERENCE_ENGINE.with(std::cell::Cell::get);
        let prev_stutter = ALLOW_UNASSIGNED_STUTTER.with(std::cell::Cell::get);
        set_use_inference_engine(use_inference);
        set_allow_unassigned_stutter(allow_stutter);
        Self {
            prev_inference,
            prev_stutter,
        }
    }
}

impl Drop for EngineOverride {
    fn drop(&mut self) {
        set_use_inference_engine(self.prev_inference);
        set_allow_unassigned_stutter(self.prev_stutter);
    }
}

/// Whether the walker is generating successors (`x' = e` binds `x'`) or initial
/// states (`x = e` binds `x`). The machine is otherwise identical, as in TLC.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Phase {
    Next,
    Init,
}

pub(crate) struct WalkCtx<'a> {
    pub vars: &'a [Arc<str>],
    /// The env keys the emitted state is read from — the primed names for
    /// `Next`, the bare variable names for `Init`.
    pub state_keys: &'a [Arc<str>],
    pub defs: &'a Definitions,
    pub phase: Phase,
    /// Whether a successor requires *every* variable assigned. Generating states
    /// (`Next`/`Init`) demands totality — an unassigned variable is not a state.
    /// `ENABLED A` is `\E vars' : A`, so a partial assignment is a legitimate
    /// witness; there totality is not required and the walk short-circuits on the
    /// first witness.
    pub require_total: bool,
    /// Whether a successor may leave variables unassigned: they keep their current
    /// values, and `Run::unassigned` records which they are. `ENABLED <<A>>_v`
    /// needs it: TLC evaluates `v` on the partial successor, so `A` may leave the
    /// variables outside `v` unassigned, and only those.
    pub partial_successors: bool,
    /// Whether the action walked can run a side effect at all
    /// (`performs_side_effect`); without one no branch is walked for its effects.
    pub side_effects: SideEffects<'a>,
    /// Whether what the walk makes of the action is kept for the run
    /// ([`super::expansions`]).
    pub keeps_expansions: bool,
}

/// Whether an action can run a side effect: known, or worked out from the action
/// the first time it is asked, once for every walk context cloned from it.
#[derive(Clone)]
pub(crate) struct SideEffects<'a> {
    action: Option<(&'a Expr, &'a Definitions)>,
    known: Rc<Cell<Option<bool>>>,
}

impl<'a> SideEffects<'a> {
    pub(crate) fn known(effects: bool) -> Self {
        Self {
            action: None,
            known: Rc::new(Cell::new(Some(effects))),
        }
    }

    /// Whether `action` can run one, which none does in a specification known to have none.
    fn of_run(action: &'a Expr, defs: &'a Definitions) -> Self {
        if !constants_are_named() {
            return Self::known(false);
        }
        Self {
            action: Some((action, defs)),
            known: Rc::new(Cell::new(None)),
        }
    }

    fn get(&self) -> bool {
        match (self.known.get(), self.action) {
            (Some(effects), _) => effects,
            (None, Some((action, defs))) => {
                let effects = performs_side_effect(action, defs);
                self.known.set(Some(effects));
                effects
            }
            (None, None) => false,
        }
    }
}

impl WalkCtx<'_> {
    /// True once a witness has been found and no further search is needed
    /// (the `ENABLED` case).
    fn satisfied(&self, run: &Run<'_>) -> bool {
        run.stopped || (!self.require_total && !run.results.is_empty())
    }
}

impl WalkCtx<'_> {
    /// What is kept of `node`, a part of the action.
    pub(super) fn part(&self, node: &Expr) -> Option<Rc<Part>> {
        match self.keeps_expansions {
            true => part_of(node, self.defs),
            false => None,
        }
    }

    /// The env key an assignment to state variable `name` binds.
    fn key_for(&self, name: &Arc<str>) -> Arc<str> {
        match self.phase {
            Phase::Next => primed_name(name),
            Phase::Init => name.clone(),
        }
    }

    /// If `expr` is an assignment target for this phase — a prime (`Next`) or a
    /// bare state variable (`Init`), possibly indexed — return its base name and
    /// key path.
    fn assign_target(
        &self,
        expr: &Expr,
        journal: &[(Arc<str>, Option<Value>)],
    ) -> Option<(Arc<str>, Vec<Expr>)> {
        match self.phase {
            Phase::Next => prime_target(expr, self.vars, self.defs, journal),
            Phase::Init => init_target(expr, self.vars, self.defs, journal),
        }
    }
}

/// The conjuncts still to be discharged, newest first — TLC's `ActionItemList`.
/// `Slice` carries a block of owned conjuncts (from `\A` expansion or `UNCHANGED`
/// desugaring) without allocating a node per item. The `usize` is the scope
/// mark: the shadow-journal length when the item was pushed, so it can be
/// discharged in the scope it was written in (see `discharge`). `AfterReplacement` is where
/// the definition of the replaced constant it names ends: what follows is not nested in it.
enum Cont<'a> {
    Nil,
    /// Records that a condition holds, for [`holds_in_steps`] and a `\A` that [`assigns_nothing`].
    Holds(&'a Cell<bool>),
    Cons(&'a Expr, usize, &'a Cont<'a>),
    Slice(&'a [Expr], usize, &'a Cont<'a>),
    AfterReplacement(&'a Arc<str>, &'a Cont<'a>),
}

/// How a `\A` is walked.
#[derive(Clone, Copy)]
enum Universals {
    /// As the conjunction of its elements: it can assign, or what follows can have another value
    /// or an effect for each way it holds.
    Conjunctions,
    /// Once, when it is found to assign nothing ([`assigns_nothing`]).
    Asked,
    /// Once, as part of one that assigns nothing.
    Conditions,
}

impl Universals {
    /// How those of the initial predicate `init` are walked.
    fn of_init(init: &Expr, ctx: &WalkCtx<'_>) -> Self {
        let varies = ctx.side_effects.get()
            || super::search_reads::uses_run_dependent_builtin(init, ctx.defs);
        match varies {
            true => Self::Conjunctions,
            false => Self::Asked,
        }
    }
}

/// The mutable state of one walk: the label to attribute to each successor, the
/// sink they are collected into, and the shadow journal.
///
/// The journal records every quantifier binding that *overwrites* an existing
/// name (`(name, value it shadowed)`), and where the body of a called
/// definition starts ([`in_call`]). A continuation item pushed at scope mark
/// `m` must be evaluated with the bindings that were live at `m`, not whatever
/// an intervening quantifier rebound — TLC gives every continuation node its own
/// context; the journal reconstructs that with one flat env. See `discharge`.
struct Run<'r> {
    action: Option<Arc<str>>,
    universals: Universals,
    results: &'r mut Vec<Transition>,
    journal: Vec<(Arc<str>, Option<Value>)>,
    /// The `LET` operators defined around the expression walked: a call of one
    /// stays in the scope of the body that defines it (see [`enter_call`]).
    local_operators: Vec<Arc<str>>,
    /// How many operators of instances were entered on the way to the expression walked: a
    /// definition of one can use what is bound around the instance.
    instances: usize,
    /// What the current branch requires of parts of variables that had no next value yet,
    /// `f'[1] = 5`. It does not give `f` a next value, whose other parts are not known: it is
    /// a condition on the one that a later conjunct gives.
    required_parts: Vec<RequiredPart>,
    /// The state keys that the `UNCHANGED`s on this branch gave a value.
    unchanged: Vec<Arc<str>>,
    /// With `WalkCtx::partial_successors`, the indices of the variables each
    /// result left unassigned, in the order of `results`.
    unassigned: Vec<Vec<usize>>,
    /// Asked of each successor with the variables it left unassigned; it can end the
    /// walk, as TLC's search for an enabled step does.
    stop_at: Option<&'r StopAt<'r>>,
    stopped: bool,
}

/// The value that the part at `path` of the variable `key` has to have.
struct RequiredPart {
    key: Arc<str>,
    path: Vec<Value>,
    value: Value,
}

impl Run<'_> {
    /// Whether `value`, which the variable `key` is about to get, has the parts that this
    /// branch requires.
    fn has_required_parts(&self, key: &Arc<str>, value: &Value) -> Result<bool> {
        for part in self.required_parts.iter().filter(|part| part.key == *key) {
            if !values_equal(&get_nested(value, &part.path)?, &part.value)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// What becomes of a successor that was just produced.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Observed {
    Keep,
    Drop,
    /// It is kept, and the walk ends.
    Stop,
}

/// Decides about a successor, given with the indices of the variables it left
/// unassigned.
pub(crate) type StopAt<'a> = dyn Fn(&Transition, &[usize]) -> Result<Observed> + 'a;

/// Who decides about the states an engine produces.
#[derive(Clone, Copy)]
pub(crate) enum Observer<'a> {
    /// Asked of those the walker produces: the inference engine asks nothing.
    OfWalker(&'a StopAt<'a>),
    /// Asked of every one, in TLC's order, so the walker produces them in either engine.
    OfEach(&'a StopAt<'a>),
}

impl<'a> Observer<'a> {
    pub(super) fn stop_at(self) -> &'a StopAt<'a> {
        match self {
            Observer::OfWalker(stop_at) | Observer::OfEach(stop_at) => stop_at,
        }
    }
}

/// Walk one action (a top-level disjunct, already labelled by the caller) and
/// append every successor it produces, asking `stop_at` about each as it is
/// produced. Returns whether `stop_at` ended the walk.
pub(crate) fn walk_next(
    action_expr: &Expr,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    action: Option<Arc<str>>,
    results: &mut Vec<Transition>,
    stop_at: Option<&StopAt<'_>>,
) -> Result<bool> {
    let mut run = Run {
        action,
        universals: Universals::Conjunctions,
        results,
        journal: Vec::new(),
        local_operators: Vec::new(),
        instances: 0,
        required_parts: Vec::new(),
        unchanged: Vec::new(),
        unassigned: Vec::new(),
        stop_at,
        stopped: false,
    };
    walk(action_expr, &Cont::Nil, env, ctx, &mut run)?;
    Ok(run.stopped)
}

/// Walk the Init predicate over one partial state, binding unprimed variables,
/// asking `stop_at` about each state as it is produced, and return the distinct
/// initial states with the number generated, before the error if there is one. The same
/// machine as `walk_next`, so `\E`/`IF`/`LET`/operator calls in Init branch
/// exactly as they do in Next.
pub(crate) fn walk_init(
    init: &Expr,
    env: &mut Env,
    vars: &[Arc<str>],
    defs: &Definitions,
    stop_at: Option<&StopAt<'_>>,
) -> Generated<super::init::InitialStates> {
    let ctx = WalkCtx {
        vars,
        state_keys: vars,
        defs,
        phase: Phase::Init,
        require_total: true,
        partial_successors: false,
        side_effects: SideEffects::of_run(init, defs),
        keeps_expansions: crate::substitution::is_context_free(),
    };
    let mut results = Vec::new();
    let mut run = Run {
        action: None,
        universals: Universals::of_init(init, &ctx),
        results: &mut results,
        journal: Vec::new(),
        local_operators: Vec::new(),
        instances: 0,
        required_parts: Vec::new(),
        unchanged: Vec::new(),
        unassigned: Vec::new(),
        stop_at,
        stopped: false,
    };
    let error = walk(init, &Cont::Nil, env, &ctx, &mut run).err();
    let generated = results.len();
    let mut first_generated: indexmap::IndexMap<crate::ast::State, usize> =
        indexmap::IndexMap::with_capacity(generated);
    for (position, transition) in results.into_iter().enumerate() {
        first_generated.entry(transition.state).or_insert(position);
    }
    let (states, first_generated_at) = first_generated.into_iter().unzip();
    Generated {
        found: super::init::InitialStates {
            states,
            first_generated_at,
            generated,
        },
        error,
    }
}

/// `ENABLED action` in the current state: does the action have any successor?
/// `ENABLED A` is `\E vars' : A`, so a partial assignment counts — an action
/// that leaves some variable unconstrained is still enabled.
pub(crate) fn walk_action_enabled(
    action: &Expr,
    env: &mut Env,
    vars: &[Arc<str>],
    state_keys: &[Arc<str>],
    defs: &Definitions,
) -> Result<bool> {
    let ctx = WalkCtx {
        vars,
        state_keys,
        defs,
        phase: Phase::Next,
        require_total: false,
        partial_successors: false,
        side_effects: SideEffects::of_run(action, defs),
        keeps_expansions: false,
    };
    let mut results = Vec::new();
    let mut run = Run {
        action: None,
        universals: Universals::Conjunctions,
        results: &mut results,
        journal: Vec::new(),
        local_operators: Vec::new(),
        instances: 0,
        required_parts: Vec::new(),
        unchanged: Vec::new(),
        unassigned: Vec::new(),
        stop_at: None,
        stopped: false,
    };
    walk(action, &Cont::Nil, env, &ctx, &mut run)?;
    Ok(!results.is_empty())
}

/// Every successor of `action` from the current state, the successors
/// `ENABLED <<A>>_v` evaluates `v` on, each with the indices of the variables it
/// leaves unassigned (which keep their values in the state, and are FALSE there without one).
pub(crate) fn walk_action_successors(
    action: &Expr,
    env: &mut Env,
    vars: &[Arc<str>],
    state_keys: &[Arc<str>],
    defs: &Definitions,
    stop_at: &StopAt<'_>,
) -> Result<Vec<(crate::ast::State, Vec<usize>)>> {
    let ctx = WalkCtx {
        vars,
        state_keys,
        defs,
        phase: Phase::Next,
        require_total: true,
        partial_successors: true,
        side_effects: SideEffects::of_run(action, defs),
        keeps_expansions: false,
    };
    let mut results = Vec::new();
    let mut run = Run {
        action: None,
        universals: Universals::Conjunctions,
        results: &mut results,
        journal: Vec::new(),
        local_operators: Vec::new(),
        instances: 0,
        required_parts: Vec::new(),
        unchanged: Vec::new(),
        unassigned: Vec::new(),
        stop_at: Some(stop_at),
        stopped: false,
    };
    walk(action, &Cont::Nil, env, &ctx, &mut run)?;
    let unassigned = run.unassigned;
    Ok(results
        .into_iter()
        .map(|t| t.state)
        .zip(unassigned)
        .collect())
}

fn walk(
    node: &Expr,
    cont: &Cont<'_>,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<()> {
    stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || {
        if ctx.satisfied(run) {
            return Ok(());
        }
        let value = match ctx.side_effects.get() {
            true => value_of_definition_used(node, env, ctx, run)?,
            false => None,
        };
        match value {
            Some(true) => advance(cont, env, ctx, run),
            Some(false) => Ok(()),
            None => walk_inner(node, cont, env, ctx, run),
        }
    })
}

/// The walk of a use of a constant that the cfg replaces by `definition`. TLC walks what the
/// definition is written as at each use, unless [`rest_is_condition`]. A definition used in it
/// has its value.
fn walk_replacement(
    definition: &Expr,
    cont: &Cont<'_>,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<()> {
    let written = match definition {
        Expr::Var(name) if ctx.side_effects.get() && !rest_is_condition(env, ctx) => {
            ctx.defs.get(name)
        }
        _ => None,
    };
    match written {
        Some((params, body)) if params.is_empty() && !contains_prime_ref(body, ctx.defs) => {
            match body.as_ref() {
                Expr::Var(_) => walk(body, cont, env, ctx, run),
                _ => stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || {
                    walk_inner(body, cont, env, ctx, run)
                }),
            }
        }
        _ => walk(definition, cont, env, ctx, run),
    }
}

/// Whether the sets are equal, as far as the parts of what is in them tell: a set or a function
/// that is not listed can be another one for all that is known.
fn is_surely_equal(left: &BTreeSet<Value>, right: &BTreeSet<Value>) -> bool {
    let (is_equal, undecided) = crate::lazy_value::noted_by(|| left == right);
    is_equal && undecided.is_none()
}

/// `body` for each element of `dom` in place of `var`, as `part`, the universal condition they are
/// of, has them when it was walked with this set.
fn body_for_each(
    var: &Arc<str>,
    dom: BTreeSet<Value>,
    body: &Expr,
    part: Option<&Part>,
) -> Rc<[Expr]> {
    let is_read = is_read_by_instance(var, body);
    let items = || -> Rc<[Expr]> {
        dom.iter()
            .map(|val| {
                let subs = [(var.clone(), Expr::Lit(val.clone()))];
                match is_read {
                    true => applied(body, &subs),
                    false => substitute_expr(body, &subs),
                }
            })
            .collect()
    };
    let expand = || (!is_read).then(|| Expansion::Elements(Rc::new(dom.clone()), items()));
    let part = part.filter(|_| !dom.is_empty());
    match part.and_then(|part| part.expansion(expand)) {
        Some(Expansion::Elements(kept_for, kept)) if is_surely_equal(&kept_for, &dom) => kept,
        _ => items(),
    }
}

fn walk_inner(
    node: &Expr,
    cont: &Cont<'_>,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<()> {
    if let Expr::Let(name, binding, argument) = node
        && let Some(place) = super::once::place_of(name, binding)
        && !(generates_states(ctx) && super::once::is_known(place, env))
        && !rest_is_condition(env, ctx)
    {
        return walk(argument, cont, env, ctx, run);
    }
    if let Expr::Eq(left, right) = node
        && let Some((name, _)) = first_assignment(left, env, ctx)
    {
        return assign_or_constrain(name, &[], right, cont, env, ctx, run);
    }
    let part = match node {
        Expr::And(_, _) => None,
        _ => ctx.part(node),
    };
    let part = part.as_deref();
    let primeless = ctx.phase == Phase::Next
        && !matches!(node, Expr::And(_, _))
        && !match part {
            Some(part) => part.primes(|| contains_prime_ref(node, ctx.defs)),
            None => contains_prime_ref(node, ctx.defs),
        };
    let is_branching = matches!(
        node,
        Expr::Or(_, _) | Expr::Exists(_, _, _) | Expr::Forall(_, _, _)
    );
    let holds_argument = || {
        (ctx.side_effects.get() || super::once::any_place())
            && !rest_is_condition(env, ctx)
            && has_argument_as_step(node, ctx.defs)
    };
    let holds_argument = primeless && holds_argument();
    let walks_primeless = primeless
        && (holds_argument
            || (ctx.side_effects.get()
                && branches_as_action(node, ctx.defs)
                && branch_runs_side_effect(node, cont, ctx)));
    if holds_argument
        && is_made_of_steps(node)
        && !(branch_runs_side_effect(node, cont, ctx) && branches_as_action(node, ctx.defs))
    {
        return match holds_in_steps(node, env, ctx, run)? {
            true => advance(cont, env, ctx, run),
            false => Ok(()),
        };
    }
    if primeless
        && !walks_primeless
        && let Ok(b) = eval_bool(node, env, ctx.defs)
    {
        return if b {
            advance(cont, env, ctx, run)
        } else {
            Ok(())
        };
    }
    if is_branching
        && !walks_primeless
        && every_variable_assigned(env, ctx)
        && (ctx.phase == Phase::Init
            || ((run.action.is_some() || !may_label(node, ctx.defs))
                && !branch_runs_side_effect(node, cont, ctx)))
    {
        return if eval_bool(node, env, ctx.defs)? {
            advance(cont, env, ctx, run)
        } else {
            Ok(())
        };
    }
    match node {
        Expr::And(l, r) => {
            let mark = run.journal.len();
            walk(l, &Cont::Cons(r, mark, cont), env, ctx, run)
        }

        Expr::Or(_, _) | Expr::LabeledAction(_, _)
            if ctx.phase == Phase::Next && run.action.is_none() && !walks_primeless =>
        {
            visit_disjuncts(node, part, ctx.defs, |disjunct, label| {
                match label {
                    Some(name) => walk_named(name, disjunct, cont, env, ctx, run)?,
                    None => walk(disjunct, cont, env, ctx, run)?,
                }
                Ok(ControlFlow::Continue(()))
            })
        }
        Expr::Or(l, r) => {
            walk(l, cont, env, ctx, run)?;
            walk(r, cont, env, ctx, run)
        }

        Expr::Var(name) => match ctx.defs.get(name) {
            Some((params, body)) if params.is_empty() => {
                let body = body.clone();
                in_call(
                    Some(name),
                    &[],
                    part,
                    env,
                    run,
                    |env, run| match walks_primeless {
                        true => walk(&body, cont, env, ctx, run),
                        false => walk_named(name.clone(), &body, cont, env, ctx, run),
                    },
                )
            }
            _ => walk_bool(node, cont, env, ctx, run),
        },
        Expr::FnCall(name, args) => match ctx.defs.get(name) {
            Some((params, body)) if params.len() == args.len() => {
                if let Some(bound) = part.and_then(|part| kept_call(part, node, ctx, run)) {
                    return in_call(Some(name), args, part, env, run, |env, run| {
                        match walks_primeless {
                            true => walk(&bound, cont, env, ctx, run),
                            false => walk_named(name.clone(), &bound, cont, env, ctx, run),
                        }
                    });
                }
                let args = arguments_of_recursion(name, params, body, args, env, ctx.defs, run);
                let defs = (ctx.defs, ctx.defs);
                if let Some(variables) = ArgumentVariables::of(params, body, &args, env, defs) {
                    let call = Expr::FnCall(name.clone(), variables.args.clone());
                    return variables.inside(env, |env| walk(&call, cont, env, ctx, run));
                }
                let (args, _places) = super::once::evaluated_once(params, body, args, env, defs);
                let subs: Vec<(Arc<str>, Expr)> =
                    params.iter().cloned().zip(args.iter().cloned()).collect();
                let bound = match params.iter().any(|param| is_read_by_instance(param, body))
                    || args.iter().any(uses_let_instance)
                {
                    true => applied(body, &subs),
                    false => substitute_expr(body, &subs),
                };
                in_call(
                    Some(name),
                    &args,
                    None,
                    env,
                    run,
                    |env, run| match walks_primeless {
                        true => walk(&bound, cont, env, ctx, run),
                        false => walk_named(name.clone(), &bound, cont, env, ctx, run),
                    },
                )
            }
            _ => walk_bool(node, cont, env, ctx, run),
        },
        Expr::CustomOp(name, left, right)
            if (!primeless || walks_primeless) && ctx.defs.contains_key(name) =>
        {
            walk(&infix_call(name, left, right), cont, env, ctx, run)
        }
        Expr::LabeledAction(_, inner) => walk(inner, cont, env, ctx, run),
        Expr::ReplacedConstant(..) if super::global_state::is_in_next_state() => {
            walk_bool(node, cont, env, ctx, run)
        }
        Expr::ReplacedConstant(name, definition) => {
            let cont = Cont::AfterReplacement(name, cont);
            within_replacement(name, definition, || {
                walk_replacement(definition, &cont, env, ctx, run)
            })
        }
        Expr::DiamondAction(action, subscript) => {
            walk(&angle_action_step(action, subscript), cont, env, ctx, run)
        }

        Expr::QualifiedCall(instance_expr, op, args) => {
            walk_qualified_call((instance_expr, op, args), part, cont, env, ctx, run)
        }

        Expr::Exists(var, domain, body) => {
            let dom = eval_elements(domain, env, ctx.defs)?;
            for val in dom {
                if ctx.satisfied(run) {
                    break;
                }
                walk_with_value(var, val, body, cont, env, ctx, run)?;
            }
            Ok(())
        }

        Expr::Forall(var, domain, body) => {
            let dom = eval_elements(domain, env, ctx.defs)?;
            let items = body_for_each(var, dom, body, part);
            if assigns_nothing(node, part, env, ctx, run) {
                let mut outcome = Ok(());
                for item in items.iter() {
                    let holds = Cell::new(false);
                    let around = std::mem::replace(&mut run.universals, Universals::Conditions);
                    outcome = walk(item, &Cont::Holds(&holds), env, ctx, run).and(outcome);
                    run.universals = around;
                    if !holds.get() {
                        return outcome;
                    }
                }
                return advance(cont, env, ctx, run).and(outcome);
            }
            let mark = run.journal.len();
            advance(&Cont::Slice(&items, mark, cont), env, ctx, run)
        }

        Expr::Unchanged(vars) => {
            let equations = || -> Rc<[Expr]> {
                unchanged_parts(vars, ctx.defs)
                    .iter()
                    .map(UnchangedPart::equation)
                    .collect()
            };
            let kept =
                part.and_then(|part| part.expansion(|| Some(Expansion::Conjuncts(equations()))));
            let items = match kept {
                Some(Expansion::Conjuncts(items)) => items,
                _ => equations(),
            };
            let mark = run.journal.len();
            let assigned = assign_unchanged(&items, env, ctx, run);
            let walked = advance(&Cont::Slice(&items[assigned..], mark, cont), env, ctx, run);
            for _ in 0..assigned {
                if let Some(key) = run.unchanged.pop() {
                    env.remove(&key);
                }
            }
            walked
        }

        Expr::If(c, t, e) => {
            if eval_bool(c, env, ctx.defs)? {
                walk(t, cont, env, ctx, run)
            } else {
                walk(e, cont, env, ctx, run)
            }
        }

        Expr::Implies(premise, conclusion) => {
            if eval_bool(premise, env, ctx.defs)? {
                walk(conclusion, cont, env, ctx, run)
            } else {
                advance(cont, env, ctx, run)
            }
        }

        Expr::Case(branches) => {
            for (guard, body) in branches {
                if eval_bool(guard, env, ctx.defs)? {
                    return walk(body, cont, env, ctx, run);
                }
            }
            Err(EvalError::domain_error("CASE: no matching branch"))
        }

        Expr::Let(name, binding, body) => {
            if super::once::place_of(name, binding).is_some() {
                return walk_bool(node, cont, env, ctx, run);
            }
            if let Some((params, op_body)) = let_definition(binding) {
                let scope = || {
                    let mut merged = ctx.defs.clone();
                    merged.insert(name.clone(), (params.clone(), Arc::new(op_body.clone())));
                    Rc::new(merged)
                };
                let kept = part.and_then(|part| part.expansion(|| Some(Expansion::Scope(scope()))));
                let merged = match kept {
                    Some(Expansion::Scope(merged)) => merged,
                    _ => scope(),
                };
                let sub_ctx = WalkCtx {
                    vars: ctx.vars,
                    state_keys: ctx.state_keys,
                    defs: &merged,
                    phase: ctx.phase,
                    require_total: ctx.require_total,
                    partial_successors: ctx.partial_successors,
                    side_effects: ctx.side_effects.clone(),
                    keeps_expansions: ctx.keeps_expansions,
                };
                run.local_operators.push(name.clone());
                let walked = walk(body, cont, env, &sub_ctx, run);
                run.local_operators.pop();
                return walked;
            }
            let expand = || {
                let names = std::slice::from_ref(name);
                is_free_of_let_instances(names, body, std::slice::from_ref(binding)).then(|| {
                    let subs = [(name.clone(), (**binding).clone())];
                    Expansion::Body(Rc::new(substitute_expr(body, &subs)))
                })
            };
            if let Some(Expansion::Body(bound)) = part.and_then(|part| part.expansion(expand)) {
                return walk(&bound, cont, env, ctx, run);
            }
            if let Some(operator) =
                super::ast_utils::operator_read_by_instance(name, binding, body, env, ctx.defs)
            {
                let bound = Expr::Let(name.clone(), Box::new(operator), body.clone());
                return walk(&bound, cont, env, ctx, run);
            }
            if is_read_by_instance(name, body) {
                let value = match eval(binding, env, ctx.defs) {
                    Ok(value) => value,
                    Err(error) => {
                        return walk_unevaluated(name, (binding, error), body, cont, env, ctx, run);
                    }
                };
                if !super::ast_utils::let_reaches_primed(name, binding, body, ctx.defs) {
                    return walk_with_value(name, value, body, cont, env, ctx, run);
                }
                if let Some(operator) =
                    super::ast_utils::operator_primed_by_instance(name, binding, body, ctx.defs)
                {
                    let bound = Expr::Let(name.clone(), Box::new(operator), body.clone());
                    return walk(&bound, cont, env, ctx, run);
                }
                let subs = [(name.clone(), (**binding).clone())];
                let (body, read) = crate::substitution::called(body, &subs, &|_| false);
                return match read.first() {
                    Some((name, _)) => walk_with_value(name, value, &body, cont, env, ctx, run),
                    None => walk(&body, cont, env, ctx, run),
                };
            }
            let bound = substitute_expr(body, &[(name.clone(), (**binding).clone())]);
            walk(&bound, cont, env, ctx, run)
        }

        Expr::Eq(l, r) => walk_eq(node, l, r, cont, env, ctx, run),

        Expr::In(elem, set) => walk_in(node, elem, set, cont, env, ctx, run),

        Expr::Subset(subset, whole)
            if let Some((name, keys)) = ctx.assign_target(subset, &run.journal)
                && keys.is_empty()
                && env.get(&ctx.key_for(&name)).is_none() =>
        {
            let is_member = || Expr::In(subset.clone(), Box::new(Expr::Powerset(whole.clone())));
            let expand = || Some(Expansion::Body(Rc::new(is_member())));
            let member = match part.and_then(|part| part.expansion(expand)) {
                Some(Expansion::Body(member)) => member,
                _ => Rc::new(is_member()),
            };
            walk(&member, cont, env, ctx, run)
        }

        _ => walk_bool(node, cont, env, ctx, run),
    }
}

/// `visit` called on each disjunct of `node` and the action it is named after, until it
/// breaks or fails. `part` is what is kept of `node`.
pub(super) fn visit_disjuncts(
    node: &Expr,
    part: Option<&Part>,
    defs: &Definitions,
    mut visit: impl FnMut(&Expr, Option<Arc<str>>) -> Result<ControlFlow<()>>,
) -> Result<()> {
    let expand = || {
        let named =
            collect_disjuncts_with_labels(node, defs)
                .into_iter()
                .map(|(disjunct, label)| NamedDisjunct {
                    is_as_written: matches!(disjunct, Cow::Borrowed(_)),
                    disjunct: disjunct.into_owned(),
                    label,
                });
        Some(Expansion::Disjuncts(named.collect()))
    };
    if let Some(Expansion::Disjuncts(named)) = part.and_then(|part| part.expansion(expand)) {
        for named in named.iter() {
            if visit(&named.disjunct, named.label.clone())?.is_break() {
                break;
            }
        }
        return Ok(());
    }
    for (disjunct, label) in collect_disjuncts_with_labels(node, defs) {
        if visit(disjunct.as_ref(), label)?.is_break() {
            break;
        }
    }
    Ok(())
}

/// The body of the operator that `node` calls with the arguments in place of its parameters,
/// kept as `part`; `None` where that depends on the state or on the call around `node`: an
/// argument that uses a `LET` operator, or that [`ArgumentVariables`] can replace.
fn kept_call(part: &Part, node: &Expr, ctx: &WalkCtx<'_>, run: &Run<'_>) -> Option<Rc<Expr>> {
    let Expr::FnCall(name, args) = node else {
        return None;
    };
    if args.iter().any(|arg| uses_local_operator(arg, run)) {
        return None;
    }
    let (params, body) = ctx.defs.get(name)?;
    let grows =
        || args.iter().any(grows_when_kept) && super::ast_utils::calls_itself(name, body, ctx.defs);
    kept_body(part, (params, body), args, (ctx.defs, ctx.defs), grows)
}

/// Whether `arg` of a recursive call is an operation on names, which would nest one level deeper
/// at each call that is kept for every state: the names have no value there.
fn grows_when_kept(arg: &Expr) -> bool {
    is_operation(arg) && !names_nothing(arg) && is_plain_operation(arg, &|_| true)
}

/// The body of an operator with `args`, the arguments of the call `part`, in place of its
/// parameters, if it can be the same in every state and the arguments do not grow with each
/// call, as `grows` tells. `defs` are the definitions the arguments
/// are evaluated in and those of the body.
fn kept_body(
    part: &Part,
    (params, body): (&[Arc<str>], &Arc<Expr>),
    args: &[Expr],
    defs: (&Definitions, &Definitions),
    grows: impl FnOnce() -> bool,
) -> Option<Rc<Expr>> {
    let expand = || {
        if grows()
            || !is_free_of_let_instances(params, body, args)
            || ArgumentVariables::are_possible(params, body, args, defs)
            || args.iter().any(|arg| super::once::may_vary(arg, defs.0))
        {
            return None;
        }
        let args = args.iter().map(|arg| number_or_written(arg, defs.0));
        let subs: Vec<(Arc<str>, Expr)> = params.iter().cloned().zip(args).collect();
        Some(Expansion::Body(Rc::new(substitute_expr(body, &subs))))
    };
    match part.expansion(expand)? {
        Expansion::Body(bound) => Some(bound),
        _ => None,
    }
}

/// `body` walked with `name` bound to `value`.
fn walk_with_value(
    name: &Arc<str>,
    value: Value,
    body: &Expr,
    cont: &Cont<'_>,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<()> {
    let shadowed = env.insert(name.clone(), value);
    run.journal.push((name.clone(), shadowed));
    let walked = walk(body, cont, env, ctx, run);
    let (name, previous) = run.journal.pop().expect("journal balanced");
    restore(env, &name, previous);
    walked
}

/// The `body` of a `LET` walked with `name` replaced by its `binding`, which raised `error`,
/// and with what an instance a `LET` declares reads as `name` as
/// [`super::core::with_unevaluated`] gives it.
fn walk_unevaluated(
    name: &Arc<str>,
    (binding, error): (&Expr, EvalError),
    body: &Expr,
    cont: &Cont<'_>,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<()> {
    let shadowed = env.remove(name);
    run.journal.push((name.clone(), shadowed));
    let walked = super::core::with_unevaluated(name, binding, error, ctx.defs, |defs| {
        let ctx = WalkCtx {
            vars: ctx.vars,
            state_keys: ctx.state_keys,
            defs,
            phase: ctx.phase,
            require_total: ctx.require_total,
            partial_successors: ctx.partial_successors,
            side_effects: ctx.side_effects.clone(),
            keeps_expansions: ctx.keeps_expansions,
        };
        let bound = substitute_expr(body, &[(name.clone(), binding.clone())]);
        walk(&bound, cont, env, &ctx, run)
    });
    let (name, previous) = run.journal.pop().expect("journal balanced");
    restore(env, &name, previous);
    walked
}

/// Whether every state variable of the phase has a value on this branch, so the rest of the
/// action is a condition TLC evaluates as an ordinary boolean.
fn every_variable_assigned(env: &Env, ctx: &WalkCtx<'_>) -> bool {
    (ctx.vars.iter()).all(|var| env.contains_key(&ctx.key_for(var)))
}

/// Whether `node`, a `\A` of an initial predicate, reads only variables that have a value on
/// this branch. It gives no variable one then, so the rest is the same for every way it holds and
/// is walked once. Each element is still walked, because TLC reports an error in a disjunct after
/// a true one, once it has met what follows the true one. `part` is what is kept of `node`: one that
/// is made anew for each state, as in an instance with parameters, is not asked, which would search
/// it each time.
fn assigns_nothing(
    node: &Expr,
    part: Option<&Part>,
    env: &Env,
    ctx: &WalkCtx<'_>,
    run: &Run<'_>,
) -> bool {
    match (run.universals, part) {
        _ if super::once::any_place() => false,
        (Universals::Conditions, _) => true,
        (Universals::Asked, Some(part)) => {
            let is_read = |var: &&Arc<str>| {
                super::ast_utils::reads_variables(node, std::slice::from_ref(var), ctx.defs)
            };
            part.read_variables(|| ctx.vars.iter().filter(is_read).cloned().collect())
                .iter()
                .all(|var| env.contains_key(var))
        }
        (Universals::Asked, None) | (Universals::Conjunctions, _) => false,
    }
}

/// Whether a definition reached here is evaluated as a condition whatever it does: TLC
/// generates a state and has assigned every variable. `ENABLED` walks the rest too.
fn rest_is_condition(env: &Env, ctx: &WalkCtx<'_>) -> bool {
    generates_states(ctx) && every_variable_assigned(env, ctx)
}

/// Whether the walk generates states, not the witnesses of an `ENABLED`.
fn generates_states(ctx: &WalkCtx<'_>) -> bool {
    ctx.require_total && !ctx.partial_successors
}

/// Whether walking `node` could name the action of the transition it yields,
/// which the walk does when no name is set yet: a disjunct of it, or of a `\/`
/// nested in it, is named like an action (`collect_disjuncts_with_labels`, which
/// also recognizes an inlined definition by its body), or it refers to a
/// definition, a `LET` (the parser's form of a call), an instance operator
/// (`I!Op`, `I(c)!Op`) or a labelled action.
fn may_label(node: &Expr, defs: &Definitions) -> bool {
    let names_a_disjunct = |expr: &Expr| {
        collect_disjuncts_with_labels(expr, defs)
            .iter()
            .any(|(_, label)| label.is_some())
    };
    names_a_disjunct(node)
        || refers_through_definitions(node, &Definitions::new(), &|expr| match expr {
            Expr::Var(name) | Expr::FnCall(name, _) | Expr::CustomOp(name, ..) => {
                defs.contains_key(name)
            }
            Expr::Let(_, _, _) | Expr::LabeledAction(_, _) | Expr::QualifiedCall(..) => true,
            Expr::Or(_, _) => names_a_disjunct(expr),
            _ => false,
        })
}

/// The value of `node` if it is the use of a definition that TLC has one for instead of
/// walking it. In a specification with a side effect the parser leaves the use of each
/// definition that can be a constant as a name, so a formula that is equal to the body of one
/// is not taken for it. What the cfg puts in the place of a definition is walked as it is
/// written, unless [`rest_is_condition`].
fn value_of_definition_used(
    node: &Expr,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &Run<'_>,
) -> Result<Option<bool>> {
    let Expr::Var(name) = node else {
        return Ok(None);
    };
    match ctx.defs.get(name) {
        Some((params, body))
            if params.is_empty()
                && !run.local_operators.contains(name)
                && !matches!(body.as_ref(), Expr::ReplacedConstant(..)) =>
        {
            match (
                crate::config::is_target_copy(name),
                rest_is_condition(env, ctx),
            ) {
                (true, false) => Ok(None),
                (true, true) => eval_bool(body, env, ctx.defs).map(Some),
                (false, _) => value_of_constant(body, env, ctx, run),
            }
        }
        _ => Ok(None),
    }
}

/// Whether `body` uses an instance that a `LET` declares, of a module that defines something
/// whose value can change. TLC takes no definition that does for a constant.
fn uses_let_instance_that_varies(body: &Expr, defs: &Definitions) -> bool {
    refers_through_definitions(body, defs, &|part| match part {
        Expr::QualifiedCall(instance, ..) => match instance.as_ref() {
            Expr::Var(alias) | Expr::FnCall(alias, _) => {
                crate::ast::is_let_instance_alias(alias)
                    && super::global_state::is_varying_instance(alias)
            }
            _ => false,
        },
        _ => false,
    })
}

/// The value of a definition without arguments, whose body is `body`, if TLC has one: no state
/// changes it, and it has one before the search, where TLC evaluates it once and no register
/// can be set. One whose evaluation runs a `TLCSet` is walked, unless [`rest_is_condition`].
/// So is one whose evaluation fails, which then fails where it is used.
fn value_of_constant(
    body: &Arc<Expr>,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &Run<'_>,
) -> Result<Option<bool>> {
    let evaluate = |env: &mut Env| {
        let is_constant = branches_as_action(body, ctx.defs)
            && !varies_in_run(body, ctx.vars, ctx.defs)
            && !uses_let_instance_that_varies(body, ctx.defs);
        if !is_constant {
            return ConstantValue::Varies;
        }
        match without_effects(|| eval_bool(body, env, ctx.defs)) {
            (_, seen) if seen.register_set => ConstantValue::SetsRegister,
            (Ok(value), seen) if !seen.effect_run => ConstantValue::Known(value),
            (Ok(_), _) => {
                eval_bool(body, env, ctx.defs).map_or(ConstantValue::Varies, ConstantValue::Known)
            }
            (Err(_), _) => ConstantValue::Varies,
        }
    };
    let value = match run.instances {
        0 => constant_value(body, || evaluate(env)),
        _ => evaluate(env),
    };
    match value {
        ConstantValue::Known(value) => Ok(Some(value)),
        ConstantValue::SetsRegister if rest_is_condition(env, ctx) => {
            eval_bool(body, env, ctx.defs).map(Some)
        }
        ConstantValue::SetsRegister | ConstantValue::Varies => Ok(None),
    }
}

/// Whether evaluating `node` can run a side effect TLC makes observable
/// (`TLCSet`, `Print`, `PrintT`, `Assert`), directly or through the definitions
/// and instance operators it calls. TLC's `getNextStates` takes every disjunct
/// and every witness of an action, even once every variable is assigned, so an
/// action whose branches run such a side effect is walked branch by branch; any
/// other is evaluated as one boolean, which yields the same successors without the
/// exponential walk.
pub(crate) fn performs_side_effect(node: &Expr, defs: &Definitions) -> bool {
    refers_through_definitions(node, defs, &|expr| match expr {
        Expr::QualifiedCall(instance, _, _) => instance_performs_side_effect(instance),
        _ => runs_effect(expr),
    })
}

/// Whether `expr` itself is a side effect.
pub(crate) fn runs_effect(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::TLCSet(_, _) | Expr::Print(_, _) | Expr::PrintT(_) | Expr::Assert(_, _)
    )
}

/// Whether a definition of the instance `instance` can run a side effect; an
/// instance that is not resolved statically (a parameterized one) is assumed to.
fn instance_performs_side_effect(instance: &Expr) -> bool {
    let Expr::Var(alias) = instance else {
        return true;
    };
    super::global_state::resolved_instance_definitions(alias).is_none_or(|instance_defs| {
        instance_defs.values().any(|(_, body)| {
            refers_through_definitions(body, &instance_defs, &|expr| {
                runs_effect(expr) || matches!(expr, Expr::QualifiedCall(..))
            })
        })
    })
}

/// Whether `node` or the rest of the action after it, `cont`, can run a side
/// effect (`performs_side_effect`): TLC runs that rest once for every disjunct and
/// every witness of `node`.
fn branch_runs_side_effect(node: &Expr, cont: &Cont<'_>, ctx: &WalkCtx<'_>) -> bool {
    if !ctx.side_effects.get() {
        return false;
    }
    let defs = ctx.defs;
    let mut current = cont;
    let mut runs = performs_side_effect(node, defs);
    while !runs {
        match current {
            Cont::Nil | Cont::Holds(_) => break,
            Cont::Cons(head, _, tail) => {
                runs = performs_side_effect(head, defs);
                current = tail;
            }
            Cont::Slice(items, _, tail) => {
                runs = items.iter().any(|item| performs_side_effect(item, defs));
                current = tail;
            }
            Cont::AfterReplacement(_, tail) => current = tail,
        }
    }
    runs
}

/// Whether walking `node` in `Next` reaches a `\/` or `\E` in action position
/// ([`reaches_as_action`]) or an instance operator (assumed to).
fn branches_as_action(node: &Expr, defs: &Definitions) -> bool {
    let branches = |part: &Expr| {
        matches!(
            part,
            Expr::Or(_, _) | Expr::Exists(_, _, _) | Expr::QualifiedCall(..)
        )
    };
    reaches_with_steps(|reached| reaches_as_action(node, &branches, defs, reached))
}

/// Whether walking `node` reaches an argument or a `LET` definition that can have another value
/// or an effect at each use, as a step: TLC evaluates it there each time and keeps no value.
fn has_argument_as_step(node: &Expr, defs: &Definitions) -> bool {
    let varies = |expr: &Expr| super::once::may_vary(expr, defs);
    let is_step = |name: &Arc<str>, place: usize| {
        reaches_with_steps(|reached| takes_as_step(name, place, defs, reached))
    };
    let is_argument = |part: &Expr| match part {
        Expr::Let(name, binding, _) if super::once::place_of(name, binding).is_some() => true,
        Expr::Let(name, binding, body) => {
            varies(binding) && reaches_with_steps(|reached| uses_as_step(name, body, defs, reached))
        }
        Expr::FnCall(name, args) => {
            (args.iter().enumerate()).any(|(place, arg)| varies(arg) && is_step(name, place))
        }
        Expr::CustomOp(name, left, right) => [left, right]
            .into_iter()
            .enumerate()
            .any(|(place, arg)| varies(arg) && is_step(name, place)),
        _ => false,
    };
    reaches_with_steps(|reached| reaches_as_action(node, &is_argument, defs, reached))
}

/// Whether the parts of `node` in action position are steps that [`holds_in_steps`] goes into.
fn is_made_of_steps(node: &Expr) -> bool {
    matches!(
        node,
        Expr::And(..)
            | Expr::Or(..)
            | Expr::If(..)
            | Expr::Implies(..)
            | Expr::Case(_)
            | Expr::Forall(..)
            | Expr::Exists(..)
    )
}

/// Whether `node`, which assigns nothing, holds with each argument that is a step in it walked
/// at its use. The rest of the action is walked once for it, not for every way it holds.
fn holds_in_steps(
    node: &Expr,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<bool> {
    let mut holds_with = |name: &Arc<str>, value, body, env: &mut Env| {
        let holds = Cell::new(false);
        walk_with_value(name, value, body, &Cont::Holds(&holds), env, ctx, run)?;
        Ok(holds.get())
    };
    match node {
        Expr::Forall(name, set, body) => {
            for value in eval_elements(set, env, ctx.defs)? {
                if !holds_with(name, value, body, env)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Expr::Exists(name, set, body) => {
            for value in eval_elements(set, env, ctx.defs)? {
                if holds_with(name, value, body, env)? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        _ => {}
    }
    let mut holds = |part: &Expr, env: &mut Env| {
        stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || {
            holds_in_steps(part, env, ctx, run)
        })
    };
    match node {
        Expr::And(l, r) => Ok(holds(l, env)? && holds(r, env)?),
        Expr::Or(l, r) => Ok(holds(l, env)? || holds(r, env)?),
        Expr::Implies(premise, conclusion) => {
            Ok(!eval_bool(premise, env, ctx.defs)? || holds(conclusion, env)?)
        }
        Expr::If(condition, then_branch, else_branch) => {
            match eval_bool(condition, env, ctx.defs)? {
                true => holds(then_branch, env),
                false => holds(else_branch, env),
            }
        }
        Expr::Case(branches) => {
            for (guard, body) in branches {
                if eval_bool(guard, env, ctx.defs)? {
                    return holds(body, env);
                }
            }
            Err(EvalError::domain_error("CASE: no matching branch"))
        }
        _ => {
            let holds = Cell::new(false);
            walk(node, &Cont::Holds(&holds), env, ctx, run)?;
            Ok(holds.get())
        }
    }
}

/// What [`reaches_as_action`] has looked at.
#[derive(Default)]
struct Reached {
    definitions: Vec<Arc<str>>,
    /// Operators with the place of the parameter that [`uses_as_step`] looked for.
    parameters: Vec<(Arc<str>, usize)>,
    /// Those of them that use it as a step.
    steps: Vec<(Arc<str>, usize)>,
}

/// Whether `reaches` holds, asked again as long as it finds more operators that use a parameter
/// as a step: one that is asked about while it is looked at counts as none that does.
fn reaches_with_steps(reaches: impl Fn(&mut Reached) -> bool) -> bool {
    let mut steps = Vec::new();
    loop {
        let known = steps.len();
        let mut reached = Reached {
            steps,
            ..Reached::default()
        };
        if reaches(&mut reached) {
            return true;
        }
        steps = reached.steps;
        if steps.len() == known {
            return false;
        }
    }
}

/// Whether walking `body` reaches a use of its parameter or `LET` definition `name` as a step.
fn uses_as_step(name: &Arc<str>, body: &Expr, defs: &Definitions, reached: &mut Reached) -> bool {
    let is_use = |part: &Expr| match part {
        Expr::Var(used) | Expr::FnCall(used, _) | Expr::CustomOp(used, ..) => used == name,
        _ => false,
    };
    let around = std::mem::take(&mut reached.definitions);
    let is_used = reaches_as_action(body, &is_use, defs, reached);
    reached.definitions = around;
    is_used
}

/// Whether the operator `name` uses the argument in `place` as a step, as far as
/// [`reaches_with_steps`] knows.
fn takes_as_step(name: &Arc<str>, place: usize, defs: &Definitions, reached: &mut Reached) -> bool {
    let Some((params, body)) = defs.get(name) else {
        return true;
    };
    let Some(param) = params.get(place) else {
        return true;
    };
    let parameter = (name.clone(), place);
    if reached.steps.contains(&parameter) {
        return true;
    }
    if reached.parameters.contains(&parameter) {
        return false;
    }
    reached.parameters.push(parameter.clone());
    let is_step = uses_as_step(param, body, defs, reached);
    if is_step {
        reached.steps.push(parameter);
    }
    is_step
}

/// Whether `is_found` holds for a part of `node` in action position: reached through
/// conjunctions, disjunctions, quantifiers, the branches of `IF`/`CASE`, the conclusion of
/// `=>`, `LET`, labels and operator calls, of an argument only where the operator has it so.
fn reaches_as_action(
    node: &Expr,
    is_found: &dyn Fn(&Expr) -> bool,
    defs: &Definitions,
    reached: &mut Reached,
) -> bool {
    if is_found(node) {
        return true;
    }
    let mut reaches = |part: &Expr| reaches_as_action(part, is_found, defs, reached);
    match node {
        Expr::And(l, r) | Expr::Or(l, r) | Expr::If(_, l, r) => reaches(l) || reaches(r),
        Expr::Let(name, binding, body) => {
            reaches(body)
                || reaches_through(binding, is_found, defs, reached, |reached| {
                    uses_as_step(name, body, defs, reached)
                })
        }
        Expr::Case(branches) => branches.iter().any(|(_, body)| reaches(body)),
        Expr::Forall(_, _, body)
        | Expr::Exists(_, _, body)
        | Expr::Implies(_, body)
        | Expr::LabeledAction(_, body)
        | Expr::ReplacedConstant(_, body)
        | Expr::DiamondAction(body, _) => reaches(body),
        Expr::Var(name) => definition_reaches(name, is_found, defs, reached),
        Expr::FnCall(name, args) => {
            (args.iter().enumerate()).any(|(place, arg)| {
                reaches_through(arg, is_found, defs, reached, |reached| {
                    takes_as_step(name, place, defs, reached)
                })
            }) || definition_reaches(name, is_found, defs, reached)
        }
        Expr::CustomOp(name, left, right) => {
            reaches(left) || reaches(right) || definition_reaches(name, is_found, defs, reached)
        }
        _ => false,
    }
}

/// Whether `arg` reaches it and `is_step` tells that `arg` is a step where it is used. When it
/// is none, the definitions that `arg` reaches it through are still to be looked at elsewhere.
fn reaches_through(
    arg: &Expr,
    is_found: &dyn Fn(&Expr) -> bool,
    defs: &Definitions,
    reached: &mut Reached,
    is_step: impl FnOnce(&mut Reached) -> bool,
) -> bool {
    let looked_at = reached.definitions.len();
    if !reaches_as_action(arg, is_found, defs, reached) {
        return false;
    }
    let is_step = is_step(reached);
    if !is_step {
        reached.definitions.truncate(looked_at);
    }
    is_step
}

fn definition_reaches(
    name: &Arc<str>,
    is_found: &dyn Fn(&Expr) -> bool,
    defs: &Definitions,
    reached: &mut Reached,
) -> bool {
    match defs.get(name) {
        Some((_, body)) if !reached.definitions.contains(name) => {
            reached.definitions.push(name.clone());
            reaches_as_action(body, is_found, defs, reached)
        }
        _ => false,
    }
}

/// Walk a named action's body, attributing the successors it emits to `label`
/// unless an enclosing action already claimed them. The label is restored on the
/// way out (including on error) so sibling disjuncts are attributed independently.
/// Matches the inference engine, which labels a transition by the innermost named
/// disjunct that produced it (`sub_action.or(action)`).
fn walk_named(
    label: Arc<str>,
    body: &Expr,
    cont: &Cont<'_>,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<()> {
    if run.action.is_some() {
        return walk(body, cont, env, ctx, run);
    }
    let written = crate::ast::written_name(&label);
    let differs = *written != *label;
    let written: Option<Arc<str>> = differs.then(|| written.into());
    run.action = Some(written.unwrap_or(label));
    let result = walk(body, cont, env, ctx, run);
    run.action = None;
    result
}

/// Discharge the continuation: pop the next pending conjunct, or run a
/// successor if none remain.
fn advance(cont: &Cont<'_>, env: &mut Env, ctx: &WalkCtx<'_>, run: &mut Run<'_>) -> Result<()> {
    match cont {
        Cont::Cons(head, mark, tail) => discharge(head, tail, *mark, env, ctx, run),
        Cont::Slice(items, mark, tail) => match items.split_first() {
            None => advance(tail, env, ctx, run),
            Some((head, rest)) => {
                discharge(head, &Cont::Slice(rest, *mark, tail), *mark, env, ctx, run)
            }
        },
        Cont::AfterReplacement(name, tail) => {
            after_replacement(name, || advance(tail, env, ctx, run))
        }
        Cont::Holds(holds) => {
            holds.set(true);
            Ok(())
        }
        Cont::Nil => emit(env, ctx, run),
    }
}

/// Record a successor once the whole relation is discharged. `ENABLED`
/// (`require_total = false`) accepts any partial assignment as a witness.
/// Generating a state (`Next`/`Init`) demands every variable assigned: a
/// variable the action left unbound is a malformed action and a hard error,
/// unless `--allow-unassigned-stutter` opts into treating it as an implicit
/// `UNCHANGED` — only possible in `Next`, where the current value exists.
fn emit(env: &mut Env, ctx: &WalkCtx<'_>, run: &mut Run<'_>) -> Result<()> {
    if let Some(part) = (run.required_parts.iter()).find(|part| env.get(&part.key).is_none()) {
        return Err(only_part_assigned(part, env, ctx, run));
    }
    if !ctx.require_total {
        run.results.push(Transition {
            state: env_to_next_state(env, ctx.vars, ctx.state_keys)?,
            action: run.action.clone(),
        });
        return Ok(());
    }

    if let Some(values) = env.all_values_of(ctx.state_keys) {
        run.results.push(Transition {
            state: super::infinite_sets::state_of(ctx.vars, values)?,
            action: run.action.clone(),
        });
        if ctx.partial_successors {
            run.unassigned.push(Vec::new());
        }
        return check_stop(&[], run);
    }

    let missing: Vec<usize> = (0..ctx.state_keys.len())
        .filter(|&i| env.get(&ctx.state_keys[i]).is_none())
        .collect();
    if ctx.phase == Phase::Next && (ctx.partial_successors || allow_unassigned_stutter()) {
        for &i in &missing {
            let without_value = ctx.partial_successors.then_some(Value::Bool(false));
            if let Some(kept) = env.get(&ctx.vars[i]).cloned().or(without_value) {
                env.insert(ctx.state_keys[i].clone(), kept);
            }
        }
        if ctx.state_keys.iter().all(|k| env.get(k).is_some()) {
            run.results.push(Transition {
                state: env_to_next_state(env, ctx.vars, ctx.state_keys)?,
                action: run.action.clone(),
            });
            if ctx.partial_successors {
                run.unassigned.push(missing.clone());
            }
            check_stop(&missing, run)?;
        }
        for &i in &missing {
            env.remove(&ctx.state_keys[i]);
        }
        return Ok(());
    }

    Err(EvalError::domain_error(format!(
        "{} (pass --allow-unassigned-stutter to treat as UNCHANGED)",
        not_assigned(&missing, ctx, run)
    )))
}

/// Which variables, by their positions `missing`, the action in progress leaves unassigned.
fn not_assigned(missing: &[usize], ctx: &WalkCtx<'_>, run: &Run<'_>) -> String {
    let names: Vec<&str> = missing.iter().map(|&i| ctx.vars[i].as_ref()).collect();
    let names = names.join(", ");
    let action = (run.action.as_ref())
        .map(|action| format!(" in action {action}"))
        .unwrap_or_default();
    format!("variable(s) not assigned{action}: {names}")
}

/// Why a step whose next value of a variable is only known in `part` is no step.
fn only_part_assigned(
    part: &RequiredPart,
    env: &Env,
    ctx: &WalkCtx<'_>,
    run: &Run<'_>,
) -> EvalError {
    let missing: Vec<usize> = (0..ctx.state_keys.len())
        .filter(|&i| match ctx.require_total && !ctx.partial_successors {
            true => env.get(&ctx.state_keys[i]).is_none(),
            false => ctx.state_keys[i] == part.key,
        })
        .collect();
    let unassigned = not_assigned(&missing, ctx, run);
    let name = part.key.trim_end_matches('\'');
    let path: String = (part.path.iter())
        .map(|key| format!("[{}]", crate::checker::format_value_capped(key)))
        .collect();
    EvalError::domain_error(format!(
        "{unassigned} \
         ({name}'{path} = ... gives only a part of {name}' its value; \
         write {name}' = [{name} EXCEPT !{path} = ...] to keep the others)"
    ))
}

/// Ask `Run::stop_at` about the successor just recorded, and leave it out if told to.
fn check_stop(unassigned: &[usize], run: &mut Run<'_>) -> Result<()> {
    if let (Some(stop_at), Some(transition)) = (run.stop_at, run.results.last()) {
        let transition = transition.clone();
        match stop_at(&transition, unassigned)? {
            Observed::Keep => {}
            Observed::Drop => {
                run.results.pop();
            }
            Observed::Stop => run.stopped = true,
        }
    }
    Ok(())
}

/// Discharge a continuation item that was pushed at scope `mark`. The journal
/// may have grown since — quantifiers entered between the push and now — so
/// unwind those shadowing bindings to reconstruct the scope the item was written
/// in, walk it, then redo them so the enclosing scopes see their own bindings
/// again (sibling disjuncts and the quantifier loops depend on it).
fn discharge(
    head: &Expr,
    tail: &Cont<'_>,
    mark: usize,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<()> {
    if run.journal.len() == mark {
        return walk(head, tail, env, ctx, run);
    }

    let mut undone: Vec<(Arc<str>, Option<Value>, Option<Value>)> = Vec::new();
    while run.journal.len() > mark {
        let (name, shadowed) = run.journal.pop().expect("journal longer than mark");
        let shadowing = env.get(&name).cloned();
        restore(env, &name, shadowed.clone());
        undone.push((name, shadowed, shadowing));
    }

    let r = walk(head, tail, env, ctx, run);

    for (name, shadowed, shadowing) in undone.into_iter().rev() {
        restore(env, &name, shadowing);
        run.journal.push((name, shadowed));
    }
    r
}

fn walk_bool(
    node: &Expr,
    cont: &Cont<'_>,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<()> {
    if eval_bool(node, env, ctx.defs)? {
        advance(cont, env, ctx, run)
    } else {
        Ok(())
    }
}

/// The variable that `x' = e` assigns, whose left side is `left`, and its primed name, if the
/// step gives it no value before.
fn first_assignment<'a>(
    left: &'a Expr,
    env: &Env,
    ctx: &WalkCtx<'_>,
) -> Option<(&'a Arc<str>, Arc<str>)> {
    match left {
        Expr::Prime(name) if ctx.phase == Phase::Next => {
            let variable = crate::intern::last_position(ctx.vars, |variable| variable, name)?;
            let key = &ctx.state_keys[variable];
            (!env.contains_key(key)).then(|| (name, key.clone()))
        }
        _ => None,
    }
}

/// Gives the variables of the first of `equations`, those of an `UNCHANGED`, their values, up
/// to one that is no `x' = x` or whose variable has a value already: how many.
fn assign_unchanged(
    equations: &[Expr],
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> usize {
    let assigned = equations.iter().map_while(|equation| match equation {
        Expr::Eq(left, right) => {
            let (name, key) = first_assignment(left, env, ctx)?;
            let value = match right.as_ref() {
                Expr::Var(read) if read == name => env.get(name).cloned()?,
                _ => return None,
            };
            if run.required_parts.iter().any(|part| part.key == key) {
                return None;
            }
            env.bind_new(key.clone(), value);
            run.unchanged.push(key);
            Some(())
        }
        _ => None,
    });
    assigned.count()
}

fn walk_eq(
    node: &Expr,
    l: &Expr,
    r: &Expr,
    cont: &Cont<'_>,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<()> {
    let lt = ctx.assign_target(l, &run.journal);
    let rt = ctx.assign_target(r, &run.journal);
    let unbound_whole = |t: &Option<(Arc<str>, Vec<Expr>)>| matches!(t, Some((n, k)) if k.is_empty() && env.get(&ctx.key_for(n)).is_none());
    if !unbound_whole(&lt)
        && let Some((name, keys)) = &rt
        && keys.is_empty()
        && env.get(&ctx.key_for(name)).is_none()
    {
        return assign_or_constrain(name, keys, l, cont, env, ctx, run);
    }
    if let Some((name, keys)) = lt {
        return assign_or_constrain(&name, &keys, r, cont, env, ctx, run);
    }
    if let Some((name, keys)) = rt {
        return assign_or_constrain(&name, &keys, l, cont, env, ctx, run);
    }
    walk_bool(node, cont, env, ctx, run)
}

/// `elem \in set`: gives an unassigned state variable each element of `set` in turn, so
/// `set` is enumerated, and tests one that has a value. The conjuncts after it are not
/// looked at, as in TLC, so `x' \in Nat /\ x' = 1` is an error and `x' = 1 /\ x' \in Nat`
/// is not.
fn walk_in(
    node: &Expr,
    elem: &Expr,
    set: &Expr,
    cont: &Cont<'_>,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<()> {
    if let Some((name, keys)) = ctx.assign_target(elem, &run.journal) {
        if keys.is_empty() {
            let key = ctx.key_for(&name);
            if env.get(&key).is_none() {
                let dom = eval_elements(set, env, ctx.defs)?;
                let mut result = Ok(());
                for val in dom {
                    if ctx.satisfied(run) {
                        break;
                    }
                    match run.has_required_parts(&key, &val) {
                        Ok(true) => {}
                        Ok(false) => continue,
                        Err(error) => {
                            result = Err(error);
                            break;
                        }
                    }
                    env.insert(key.clone(), val);
                    result = advance(cont, env, ctx, run);
                    if result.is_err() {
                        break;
                    }
                }
                env.remove(&key);
                return result;
            }
        } else if env.get(&ctx.key_for(&name)).is_none() {
            let dom = eval_elements(set, env, ctx.defs)?;
            let mut result = Ok(());
            for val in dom {
                if ctx.satisfied(run) {
                    break;
                }
                result = assign_or_constrain(&name, &keys, &Expr::Lit(val), cont, env, ctx, run);
                if result.is_err() {
                    break;
                }
            }
            return result;
        }
    }
    walk_bool(node, cont, env, ctx, run)
}

fn evaluated(keys: &[Expr], env: &mut Env, defs: &Definitions) -> Result<Vec<Value>> {
    keys.iter().map(|key| eval(key, env, defs)).collect()
}

/// Bind `name'` to the value of `rhs`, or, if it is already bound, treat the equality as a
/// constraint. The value of a part of it, at `keys`, is one in either case: on the value that
/// it has or on the one that it gets.
fn assign_or_constrain(
    name: &Arc<str>,
    keys: &[Expr],
    rhs: &Expr,
    cont: &Cont<'_>,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<()> {
    let key = ctx.key_for(name);
    let rhs_val = eval(rhs, env, ctx.defs)?;
    let path = evaluated(keys, env, ctx.defs)?;

    if let Some(existing) = env.get(&key) {
        return match values_equal(&get_nested(existing, &path)?, &rhs_val)? {
            true => advance(cont, env, ctx, run),
            false => Ok(()),
        };
    }
    if path.is_empty() {
        if !run.has_required_parts(&key, &rhs_val)? {
            return Ok(());
        }
        env.bind_new(key.clone(), rhs_val);
        let walked = advance(cont, env, ctx, run);
        env.remove(&key);
        return walked;
    }
    if ctx.phase == Phase::Init {
        return Err(EvalError::domain_error(format!(
            "cannot assign an element of `{name}` before `{name}` has a value; \
             assign the whole variable first"
        )));
    }
    run.required_parts.push(RequiredPart {
        key,
        path,
        value: rhs_val,
    });
    let walked = advance(cont, env, ctx, run);
    run.required_parts.pop();
    walked
}

/// The definitions an instance operator is evaluated in, its parameters and its body.
type InstanceOperator = (Rc<Definitions>, Vec<Arc<str>>, Arc<Expr>);

/// Resolve an instance operator to `(merged defs, params, body)`, then
/// substitute the call arguments and walk the body as an action.
fn walk_qualified_call(
    (instance_expr, op, args): (&Expr, &Arc<str>, &[Expr]),
    part: Option<&Part>,
    cont: &Cont<'_>,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<()> {
    use super::global_state::RESOLVED_INSTANCES;

    let resolved: Option<InstanceOperator> = match instance_expr {
        Expr::Var(instance_name) => RESOLVED_INSTANCES.with(|r| {
            let instances = r.borrow();
            let instance_defs = instances.get(instance_name)?;
            let (params, body) = instance_defs.get(op)?;
            let merged = with_resolved_instance(ctx.defs, instance_name, || {
                super::with_instance_definitions(ctx.defs, instance_name, instance_defs)
            });
            Some((merged, params.clone(), body.clone()))
        }),
        Expr::FnCall(instance_name, instance_args) => {
            let vars = super::global_state::state_vars_in_scope();
            let inst_args = super::instance_arguments(
                instance_args,
                env,
                ctx.defs,
                vars.as_deref().or(Some(ctx.vars)),
            );
            super::global_state::parameterized_definitions(instance_name, inst_args).and_then(
                |instance_defs| {
                    let key = crate::ast::instance_key(instance_name, op);
                    let (params, body) = instance_defs.get(&key).cloned()?;
                    let merged =
                        super::with_instance_definitions(ctx.defs, instance_name, &instance_defs);
                    Some((Rc::new(merged), params, body))
                },
            )
        }
        _ => None,
    };

    let Some((merged, params, body)) = resolved else {
        let fallback =
            Expr::QualifiedCall(Box::new(instance_expr.clone()), op.clone(), args.to_vec());
        return walk_bool(&fallback, cont, env, ctx, run);
    };

    if params.len() != args.len() {
        let fallback =
            Expr::QualifiedCall(Box::new(instance_expr.clone()), op.clone(), args.to_vec());
        return walk_bool(&fallback, cont, env, ctx, run);
    }

    let merged = merged.as_ref();
    let defs = (ctx.defs, merged);
    let sub_ctx = WalkCtx {
        vars: ctx.vars,
        state_keys: ctx.state_keys,
        defs: merged,
        phase: ctx.phase,
        require_total: ctx.require_total,
        partial_successors: ctx.partial_successors,
        side_effects: ctx.side_effects.clone(),
        keeps_expansions: ctx.keeps_expansions,
    };
    let constant = match instance_expr {
        Expr::Var(alias) | Expr::FnCall(alias, _)
            if args.is_empty() && !crate::ast::is_let_instance_alias(alias) =>
        {
            Some(body.clone())
        }
        _ => None,
    };
    let is_kept_apart = |arg: &Expr| {
        super::ast_utils::is_operator_reference(arg, env, ctx.defs) || uses_local_operator(arg, run)
    };
    let kept = part
        .filter(|_| matches!(instance_expr, Expr::Var(_)) && !args.iter().any(is_kept_apart))
        .and_then(|part| kept_body(part, (&params, &body), args, defs, || false));
    if let Some(bound) = kept {
        return in_call(None, args, part, env, run, |env, run| {
            walk_instance_operator(&bound, constant.as_ref(), cont, env, &sub_ctx, run)
        });
    }
    let args = arguments_of_call(&params, &body, args, env, defs);
    if let Some(variables) = ArgumentVariables::of(&params, &body, &args, env, defs) {
        let args = variables.args.clone();
        return variables.inside(env, |env| {
            walk_qualified_call((instance_expr, op, &args), None, cont, env, ctx, run)
        });
    }
    let (args, _places) = super::once::evaluated_once(&params, &body, args, env, defs);
    let args = args.as_ref();
    let subs: Vec<(Arc<str>, Expr)> = params.into_iter().zip(args.iter().cloned()).collect();
    let carries_names = args.iter().any(|arg| {
        super::ast_utils::is_operator_reference(arg, env, ctx.defs)
            || uses_local_operator(arg, run)
            || uses_let_instance(arg)
    });
    let is_read = subs
        .iter()
        .any(|(param, _)| is_read_by_instance(param, &body));
    let bound_body = match carries_names || is_read {
        true => applied(&body, &subs),
        false => substitute_expr(&body, &subs),
    };
    let arguments: Vec<Expr> = match instance_expr {
        Expr::FnCall(_, instance_args) => instance_args.iter().chain(args).cloned().collect(),
        _ => args.to_vec(),
    };
    in_call(None, &arguments, None, env, run, |env, run| {
        walk_instance_operator(&bound_body, constant.as_ref(), cont, env, &sub_ctx, run)
    })
}

/// Walks `body`, that of an operator of an instance, or uses its value if TLC has one for the
/// definition whose body is `constant`: one without arguments, of an instance no `LET` declares.
fn walk_instance_operator(
    body: &Expr,
    constant: Option<&Arc<Expr>>,
    cont: &Cont<'_>,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<()> {
    run.instances += 1;
    let value = match constant.filter(|_| ctx.side_effects.get()) {
        Some(constant) => value_of_constant(constant, env, ctx, run),
        None => Ok(None),
    };
    let walked = value.and_then(|value| match value {
        Some(true) => advance(cont, env, ctx, run),
        Some(false) => Ok(()),
        None => walk(body, cont, env, ctx, run),
    });
    run.instances -= 1;
    walked
}

/// Whether `arg` uses a `LET` operator defined around the call it is an argument of.
fn uses_local_operator(arg: &Expr, run: &Run<'_>) -> bool {
    run.local_operators
        .iter()
        .any(|operator| super::ast_utils::mentions(arg, operator))
}

/// `args` of a call of the operator `name`, each that uses a `LET` operator defined around
/// the call replaced by its value when `name` calls itself: the call can be inside an
/// earlier call of `name`, and the body defines the `LET` operator again, with other values
/// of the names it reads. An argument whose parameter the body primes, or that has no value
/// here, stays an expression. Of the other arguments, an operation on what has a value here
/// is replaced by its value, so that `n - 1` does not grow with the depth of the recursion.
fn arguments_of_recursion<'a>(
    name: &Arc<str>,
    params: &[Arc<str>],
    body: &Expr,
    args: &'a [Expr],
    env: &mut Env,
    defs: &Definitions,
    run: &Run<'_>,
) -> Cow<'a, [Expr]> {
    let uses_local = |arg: &Expr| uses_local_operator(arg, run);
    let is_recursive =
        args.iter().any(uses_local) && super::ast_utils::calls_itself(name, body, defs);
    if !is_recursive {
        let args = arguments_of_call(params, body, args, env, (defs, defs));
        if !args.iter().any(is_operation) {
            return args;
        }
        let calls_itself =
            args.iter().any(grows_when_kept) && super::ast_utils::calls_itself(name, body, defs);
        let valued = args.iter().zip(params).map(|(arg, param)| {
            let has_one_value = names_nothing(arg)
                || calls_itself
                    && is_operation(arg)
                    && is_plain_operation(arg, &|name| {
                        env.contains_key(name) || is_plain_definition(name, defs)
                    })
                    && !super::ast_utils::reaches_primed(body, std::slice::from_ref(param), defs);
            match has_one_value {
                true => valued(arg, env, defs),
                false => arg.clone(),
            }
        });
        return Cow::Owned(valued.collect());
    }
    let valued = args.iter().zip(params).map(|(arg, param)| {
        let is_expression = !uses_local(arg)
            || super::ast_utils::is_operator_reference(arg, env, defs)
            || contains_prime_ref(arg, defs)
            || super::ast_utils::reaches_primed(body, std::slice::from_ref(param), defs);
        match is_expression {
            true => arg.clone(),
            false => eval(arg, env, defs).map_or_else(|_| arg.clone(), Expr::Lit),
        }
    });
    Cow::Owned(valued.collect())
}

/// The value of an `arg` that names nothing, any other as it is written.
fn number_or_written(arg: &Expr, defs: &Definitions) -> Expr {
    Some(arg)
        .filter(|arg| names_nothing(arg))
        .map_or_else(|| arg.clone(), |arg| valued(arg, &mut Env::new(), defs))
}

/// `arg` as its value, or as it is written when it has none. TLC does not list an interval, a
/// function, a filter or a map before something needs all of it, so an interval keeps the
/// values of its bounds, and the others stay expressions.
fn valued(arg: &Expr, env: &mut Env, defs: &Definitions) -> Expr {
    let pair = |build: fn(Box<Expr>, Box<Expr>) -> Expr, l: &Expr, r: &Expr, env: &mut Env| {
        let left = valued(l, env, defs);
        build(Box::new(left), Box::new(valued(r, env, defs)))
    };
    match arg {
        _ if !is_listed_late(arg) => eval(arg, env, defs).map_or_else(|_| arg.clone(), Expr::Lit),
        Expr::SetRange(l, r) => pair(Expr::SetRange, l, r, env),
        Expr::Union(l, r) => pair(Expr::Union, l, r, env),
        Expr::Intersect(l, r) => pair(Expr::Intersect, l, r, env),
        Expr::SetMinus(l, r) => pair(Expr::SetMinus, l, r, env),
        Expr::If(condition, then_branch, else_branch) => match eval(condition, env, defs) {
            Ok(Value::Bool(true)) => valued(then_branch, env, defs),
            Ok(Value::Bool(false)) => valued(else_branch, env, defs),
            _ => arg.clone(),
        },
        _ => arg.clone(),
    }
}

/// Whether the value of `arg` can be an interval, a function, a filter or a map as written, or
/// have one as a part.
fn is_listed_late(arg: &Expr) -> bool {
    crate::lazy_value::one_level(|| match arg {
        Expr::SetRange(..) | Expr::FnDef(..) | Expr::SetFilter(..) | Expr::SetMap(..) => true,
        Expr::Union(l, r) | Expr::Intersect(l, r) | Expr::SetMinus(l, r) => {
            is_listed_late(l) || is_listed_late(r)
        }
        Expr::Concat(l, r) | Expr::Append(l, r) => is_listed_late(l) || is_listed_late(r),
        Expr::If(_, l, r) => is_listed_late(l) || is_listed_late(r),
        Expr::SetEnum(parts) | Expr::TupleLit(parts) => parts.iter().any(is_listed_late),
        _ => false,
    })
}

/// Whether `arg` is an operation on numbers written out, so that it has one value wherever it
/// is evaluated.
fn names_nothing(arg: &Expr) -> bool {
    is_operation(arg) && is_plain_operation(arg, &|_| false)
}

fn is_operation(arg: &Expr) -> bool {
    !matches!(arg, Expr::Lit(_) | Expr::Var(_))
}

/// Whether `name` is a definition without parameters that primes nothing, makes no random
/// choice and has no side effect, so that it has one value in a state.
fn is_plain_definition(name: &Arc<str>, defs: &Definitions) -> bool {
    defs.get(name).is_some_and(|(params, body)| {
        params.is_empty()
            && !contains_prime_ref(body, defs)
            && !super::search_reads::uses_run_dependent_builtin(body, defs)
    })
}

/// Whether `expr` only computes with literals and the names that `has_value` accepts, by
/// operators on numbers, Booleans, sets, sequences and functions without a prime or a call.
fn is_plain_operation(expr: &Expr, has_value: &dyn Fn(&Arc<str>) -> bool) -> bool {
    crate::lazy_value::one_level(|| {
        let is_part = |part: &Expr| is_plain_operation(part, has_value);
        match expr {
            Expr::Lit(_) => true,
            Expr::Var(name) => has_value(name),
            Expr::Add(l, r) | Expr::Sub(l, r) | Expr::Mul(l, r) => is_part(l) && is_part(r),
            Expr::Div(l, r) | Expr::Mod(l, r) | Expr::Exp(l, r) => is_part(l) && is_part(r),
            Expr::Eq(l, r) | Expr::Neq(l, r) => is_part(l) && is_part(r),
            Expr::Lt(l, r) | Expr::Le(l, r) => is_part(l) && is_part(r),
            Expr::Gt(l, r) | Expr::Ge(l, r) => is_part(l) && is_part(r),
            Expr::And(l, r) | Expr::Or(l, r) => is_part(l) && is_part(r),
            Expr::Implies(l, r) | Expr::Equiv(l, r) => is_part(l) && is_part(r),
            Expr::In(l, r) | Expr::NotIn(l, r) | Expr::Subset(l, r) => is_part(l) && is_part(r),
            Expr::Union(l, r) | Expr::Intersect(l, r) => is_part(l) && is_part(r),
            Expr::SetMinus(l, r) | Expr::SetRange(l, r) => is_part(l) && is_part(r),
            Expr::Concat(l, r) | Expr::Append(l, r) => is_part(l) && is_part(r),
            Expr::FnApp(l, r) => is_part(l) && is_part(r),
            Expr::Neg(operand) | Expr::Not(operand) => is_part(operand),
            Expr::Tail(operand) | Expr::Head(operand) | Expr::Len(operand) => is_part(operand),
            Expr::Cardinality(operand) => is_part(operand),
            Expr::RecordAccess(operand, _) | Expr::TupleAccess(operand, _) => is_part(operand),
            Expr::SetEnum(parts) | Expr::TupleLit(parts) => parts.iter().all(is_part),
            Expr::FnDef(bound, domain, body)
            | Expr::SetFilter(bound, domain, body)
            | Expr::SetMap(bound, domain, body)
            | Expr::Exists(bound, domain, body)
            | Expr::Forall(bound, domain, body)
            | Expr::Choose(bound, domain, body) => {
                is_part(domain)
                    && is_plain_operation(body, &|name| name == bound || has_value(name))
            }
            Expr::If(condition, then_branch, else_branch) => {
                is_part(condition) && is_part(then_branch) && is_part(else_branch)
            }
            _ => false,
        }
    })
}

/// `args` of a call, each that uses an instance a `LET` declares replaced by its value
/// ([`value_of_let_instance`]) unless `body`, or an operator among `args` that it passes the
/// parameter to, primes its parameter. The arguments are read with the first definitions and
/// `body` with the second.
pub(super) fn arguments_of_call<'a>(
    params: &[Arc<str>],
    body: &Expr,
    args: &'a [Expr],
    env: &mut Env,
    (defs, body_defs): (&Definitions, &Definitions),
) -> Cow<'a, [Expr]> {
    if !args.iter().any(uses_let_instance) {
        return Cow::Borrowed(args);
    }
    let is_operator = |arg: &&Expr| super::ast_utils::is_operator_reference(arg, env, defs);
    let operators: Vec<(Arc<str>, Expr)> = params
        .iter()
        .zip(args)
        .filter(|(_, arg)| is_operator(arg))
        .map(|(param, arg)| (param.clone(), arg.clone()))
        .collect();
    let body = match operators.is_empty() {
        true => Cow::Borrowed(body),
        false => Cow::Owned(substitute_expr(body, &operators)),
    };
    let valued = args.iter().zip(params).map(|(arg, param)| {
        let is_primed =
            || super::ast_utils::reaches_primed(&body, std::slice::from_ref(param), body_defs);
        value_of_let_instance(arg, env, defs)
            .filter(|_| !is_primed())
            .unwrap_or_else(|| arg.clone())
    });
    Cow::Owned(valued.collect())
}

/// The journal entry that opens the body of a called definition: the names a
/// quantifier bound before it are not in that body's scope.
const CALL_SCOPE: &str = "$call";

/// Run `walk` on the body of a call of the definition `name` (none for an
/// instance operator) with `args`: unless `name` is a `LET` operator, whose body
/// is in the scope that defines it, the names bound around the call are out of
/// the body's lexical scope, except those an argument carries into it. The
/// journal records that scope, so a continuation item outside the call is
/// discharged in its own. `part` is what is kept of the call.
fn in_call(
    name: Option<&Arc<str>>,
    args: &[Expr],
    part: Option<&Part>,
    env: &mut Env,
    run: &mut Run<'_>,
    walk: impl FnOnce(&mut Env, &mut Run<'_>) -> Result<()>,
) -> Result<()> {
    if name.is_some_and(|name| run.local_operators.contains(name)) {
        return walk(env, run);
    }
    let carried: Vec<Arc<str>> = run
        .journal
        .iter()
        .rev()
        .take_while(|(bound, _)| bound.as_ref() != CALL_SCOPE)
        .map(|(bound, _)| bound.clone())
        .filter(|bound| match part {
            Some(part) => part.mentions(bound, args),
            None => args.iter().any(|arg| expr_references(arg, bound)),
        })
        .collect();
    let mark = run.journal.len();
    run.journal.push((Arc::from(CALL_SCOPE), None));
    for bound in carried.into_iter().rev() {
        let value = env.get(&bound).cloned();
        run.journal.push((bound, value));
    }
    let walked = walk(env, run);
    while run.journal.len() > mark {
        if let Some((name, value)) = run.journal.pop() {
            restore(env, &name, value);
        }
    }
    walked
}

/// Whether `name` is bound by a quantifier in the lexical scope the walk is in.
fn lexically_bound(journal: &[(Arc<str>, Option<Value>)], name: &Arc<str>) -> bool {
    journal
        .iter()
        .rev()
        .take_while(|(bound, _)| bound.as_ref() != CALL_SCOPE)
        .any(|(bound, _)| bound == name)
}

/// If `expr` is a state variable, an indexed access rooted at one, or a definition
/// without parameters that stands for one, return the variable and the key path,
/// which is what an equality assigns in `Init`. An entry of such a definition is
/// only compared.
fn init_target(
    expr: &Expr,
    vars: &[Arc<str>],
    defs: &Definitions,
    journal: &[(Arc<str>, Option<Value>)],
) -> Option<(Arc<str>, Vec<Expr>)> {
    let resolver = DefinedVariable { vars, defs };
    key_path_target(expr, &|e| match e {
        Expr::Var(name) if vars.contains(name) => Some(name.clone()),
        _ if !std::ptr::eq(e, expr) => None,
        Expr::Var(name) if lexically_bound(journal, name) => None,
        Expr::Var(_) | Expr::QualifiedCall(..) => {
            resolver.follow(e, Tense::Now, &Scope::Root, &[], &mut Vec::new())
        }
        _ => None,
    })
}

/// Unwind an (indexed) assignment target — `base`, `base[k]`, `base.f`,
/// `base[i]` — into its root name and key path. `base_name` recognises the root
/// for the phase (a prime for `Next`, a bare state variable for `Init`).
fn key_path_target(
    expr: &Expr,
    base_name: &impl Fn(&Expr) -> Option<Arc<str>>,
) -> Option<(Arc<str>, Vec<Expr>)> {
    match expr {
        Expr::FnApp(f, key) => {
            let (name, mut keys) = key_path_target(f, base_name)?;
            keys.push((**key).clone());
            Some((name, keys))
        }
        Expr::RecordAccess(r, field) => {
            let (name, mut keys) = key_path_target(r, base_name)?;
            keys.push(Expr::Lit(Value::Str(field.clone())));
            Some((name, keys))
        }
        Expr::TupleAccess(t, idx) => {
            let (name, mut keys) = key_path_target(t, base_name)?;
            keys.push(Expr::Lit(Value::Int(*idx as i64 + 1)));
            Some((name, keys))
        }
        other => base_name(other).map(|name| (name, Vec::new())),
    }
}

/// If `expr` is a prime, or an indexed access rooted at a prime, return the base
/// variable name and the key path (outermost first). A primed definition
/// without parameters (`Op'`, as an unnamed `INSTANCE` leaves it, or an instance
/// operator `I!Op'`) is the prime of the state variable it stands for, as TLC's
/// `getPrimedVar` follows it, and so is a definition whose body is a primed
/// variable, but an entry of the latter is only compared. A name a quantifier binds in the lexical scope
/// ([`lexically_bound`]) is never a definition: `y' = 2` under `\E y \in S` is
/// no assignment.
fn prime_target(
    expr: &Expr,
    vars: &[Arc<str>],
    defs: &Definitions,
    journal: &[(Arc<str>, Option<Value>)],
) -> Option<(Arc<str>, Vec<Expr>)> {
    key_path_target(expr, &|e| match e {
        Expr::Prime(name) | Expr::Var(name)
            if !vars.contains(name) && lexically_bound(journal, name) =>
        {
            None
        }
        _ if !std::ptr::eq(e, expr) && !is_primed(e) => None,
        _ => primed_variable(e, vars, defs),
    })
}

/// Whether `expr` is a name or a call with a prime.
pub(crate) fn is_primed(expr: &Expr) -> bool {
    matches!(expr, Expr::Prime(_)) || crate::substitution::primed_call(expr).is_some()
}

/// The state variable whose next value `expr` is: `x'` for a state variable `x`,
/// a primed definition without parameters (`Op'`, `I!Op'`, `I!K!Op'`) whose body
/// stands for `x`, or such a definition whose body stands for `x'`
/// ([`DefinedVariable::follow`]).
pub(crate) fn primed_variable(
    expr: &Expr,
    vars: &[Arc<str>],
    defs: &Definitions,
) -> Option<Arc<str>> {
    let resolver = DefinedVariable { vars, defs };
    match expr {
        Expr::Prime(name) if vars.contains(name) => Some(name.clone()),
        Expr::Var(name) if vars.contains(name) || !defs.contains_key(name) => None,
        _ => resolver.follow(expr, Tense::Next, &Scope::Root, &[], &mut Vec::new()),
    }
}

/// The definitions a name read in a followed definition body refers to: those
/// the walk sees, or the substituted definitions of a named instance.
#[derive(Clone, PartialEq)]
enum Scope {
    Root,
    Instance(Arc<str>),
}

/// Which value of a state variable [`DefinedVariable::follow`] looks for.
#[derive(Clone, Copy, PartialEq)]
enum Tense {
    Now,
    Next,
}

/// Follows a definition without parameters to the state variable its body
/// stands for, resolving every name in the scope it is read in.
struct DefinedVariable<'a> {
    vars: &'a [Arc<str>],
    defs: &'a Definitions,
}

impl DefinedVariable<'_> {
    /// The state variable whose value `expr` is, that in the next state for
    /// [`Tense::Next`], read in `scope` under the `LET`
    /// names `lets` (innermost last, with the value each binds, none for an
    /// operator with parameters or a function): a state variable, a `LET` name
    /// whose value does, a definition without parameters of `scope` or an
    /// instance operator without parameters (`I!Op`, `I!J!Op`, its body read in
    /// the instance, which reads `lets` when a `LET` declares it) whose body
    /// does, or a `LET` whose body does. A
    /// parameterized instance `P(a)!Op` stands for no variable, as in TLC.
    fn follow(
        &self,
        expr: &Expr,
        tense: Tense,
        scope: &Scope,
        lets: &[(Arc<str>, Option<&Expr>)],
        followed: &mut Vec<(Scope, Arc<str>)>,
    ) -> Option<Arc<str>> {
        if tense == Tense::Next {
            if let Expr::Prime(name) = expr {
                let name = Expr::Var(name.clone());
                return self.follow(&name, Tense::Now, scope, lets, followed);
            }
            if let Some(call) = crate::substitution::primed_call(expr) {
                return self.follow(call, Tense::Now, scope, lets, followed);
            }
        }
        let (definition_scope, name) = match expr {
            Expr::Var(name) => {
                if let Some(index) = lets.iter().rposition(|(bound, _)| bound == name) {
                    let value = lets[index].1?;
                    return self.follow(value, tense, scope, &lets[..index], followed);
                }
                if self.vars.contains(name) {
                    return (tense == Tense::Now).then(|| name.clone());
                }
                (scope.clone(), name.clone())
            }
            Expr::QualifiedCall(instance, op, args) if args.is_empty() => match instance.as_ref() {
                Expr::Var(alias) => (Scope::Instance(alias.clone()), op.clone()),
                _ => return None,
            },
            Expr::Let(bound, binding, body) => {
                let value = match let_definition(binding) {
                    Some((params, value))
                        if params.is_empty() && !matches!(value, Expr::FnDef(..)) =>
                    {
                        Some(value)
                    }
                    Some(_) => None,
                    None => Some(binding.as_ref()),
                };
                let mut inner = lets.to_vec();
                inner.push((bound.clone(), value));
                return self.follow(body, tense, scope, &inner, followed);
            }
            _ => return None,
        };
        if followed
            .iter()
            .any(|(s, n)| *s == definition_scope && *n == name)
        {
            return None;
        }
        let (body_scope, body) = self.definition(&definition_scope, &name)?;
        let around = match &definition_scope {
            Scope::Instance(alias) if crate::ast::is_let_instance_alias(alias) => lets,
            _ => &[],
        };
        followed.push((definition_scope, name));
        self.follow(&body, tense, &body_scope, around, followed)
    }

    /// The body of the definition `name` without parameters in `scope`, with the
    /// scope its body is read in. A name an instance does not define came in
    /// through a substitution (`WITH r <- Tgt`), written in the root's scope.
    fn definition(&self, scope: &Scope, name: &Arc<str>) -> Option<(Scope, Arc<Expr>)> {
        let body_without_params = |definition: &(Vec<Arc<str>>, Arc<Expr>)| match definition {
            (params, body) if params.is_empty() => Some(body.clone()),
            _ => None,
        };
        let instance_definition = match scope {
            Scope::Root => None,
            Scope::Instance(alias) => {
                Some(super::global_state::RESOLVED_INSTANCES.with(|instances| {
                    instances
                        .borrow()
                        .get(alias)
                        .map(|definitions| definitions.get(name).cloned())
                })?)
            }
        };
        match instance_definition {
            Some(Some(definition)) => Some((scope.clone(), body_without_params(&definition)?)),
            _ => Some((Scope::Root, body_without_params(self.defs.get(name)?)?)),
        }
    }
}

fn restore(env: &mut Env, key: &Arc<str>, prev: Option<Value>) {
    match prev {
        Some(v) => {
            env.insert(key.clone(), v);
        }
        None => {
            env.remove(key);
        }
    }
}
