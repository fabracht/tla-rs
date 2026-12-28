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
use super::global_state::{ConstantValue, constant_value, constants_are_named, without_effects};
use super::helpers::{
    eval_bool, eval_set_within_bound, get_nested, is_non_enumerable_set_expr, update_nested_value,
};
use super::search_reads::{after_replacement, within_replacement};
use super::state::env_to_next_state;
use crate::ast::{Env, Expr, Transition, Value};
use crate::eval::expr_references;
use crate::intern::primed_name;
use crate::substitution::{
    angle_action_step, applied, is_read_by_instance, substitute_expr, uses_let_instance,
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

    fn of(action: &'a Expr, defs: &'a Definitions) -> Self {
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
            Phase::Init => init_target(expr, self.vars),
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
    Cons(&'a Expr, usize, &'a Cont<'a>),
    Slice(&'a [Expr], usize, &'a Cont<'a>),
    AfterReplacement(&'a Arc<str>, &'a Cont<'a>),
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
    results: &'r mut Vec<Transition>,
    journal: Vec<(Arc<str>, Option<Value>)>,
    /// The `LET` operators defined around the expression walked: a call of one
    /// stays in the scope of the body that defines it (see [`enter_call`]).
    local_operators: Vec<Arc<str>>,
    /// How many operators of instances were entered on the way to the expression walked: a
    /// definition of one can use what is bound around the instance.
    instances: usize,
    /// The `(state key, key path)` pairs already assigned on the current branch.
    /// A second assignment to the same path is a *constraint* (compare), not an
    /// overwrite — `f'[1] = 5 /\ f'[1] = 6` is unsatisfiable, and a `\A` that
    /// sets every index must not be silently overwritten by a later `f'[i] = e`.
    assigned_paths: Vec<(Arc<str>, Vec<Value>)>,
    /// State keys bound as a *whole* on this branch (`f' = g`, `f' \in S`, or an
    /// `UNCHANGED f`). A later indexed reference to such a key is a constraint on
    /// the value already there, not an overwrite — `f' = g /\ f'[1] = 5` requires
    /// `g[1] = 5`, it does not rebind index 1 to 5.
    fully_assigned: Vec<Arc<str>>,
    /// Membership constraints (`x' \in S`) over a non-enumerable set that could
    /// not assign the variable and were deferred until a sibling conjunct binds
    /// it. Checked as boolean guards when the state is emitted.
    deferred_guards: Vec<Expr>,
    /// With `WalkCtx::partial_successors`, the indices of the variables each
    /// result left unassigned, in the order of `results`.
    unassigned: Vec<Vec<usize>>,
    /// Asked of each successor with the variables it left unassigned; it can end the
    /// walk, as TLC's search for an enabled step does.
    stop_at: Option<&'r StopAt<'r>>,
    stopped: bool,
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
        results,
        journal: Vec::new(),
        local_operators: Vec::new(),
        instances: 0,
        assigned_paths: Vec::new(),
        fully_assigned: Vec::new(),
        deferred_guards: Vec::new(),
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
        side_effects: match constants_are_named() {
            true => SideEffects::of(init, defs),
            false => SideEffects::known(false),
        },
    };
    let mut results = Vec::new();
    let mut run = Run {
        action: None,
        results: &mut results,
        journal: Vec::new(),
        local_operators: Vec::new(),
        instances: 0,
        assigned_paths: Vec::new(),
        fully_assigned: Vec::new(),
        deferred_guards: Vec::new(),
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
        side_effects: SideEffects::of(action, defs),
    };
    let mut results = Vec::new();
    let mut run = Run {
        action: None,
        results: &mut results,
        journal: Vec::new(),
        local_operators: Vec::new(),
        instances: 0,
        assigned_paths: Vec::new(),
        fully_assigned: Vec::new(),
        deferred_guards: Vec::new(),
        unassigned: Vec::new(),
        stop_at: None,
        stopped: false,
    };
    walk(action, &Cont::Nil, env, &ctx, &mut run)?;
    Ok(!results.is_empty())
}

/// Every successor of `action` from the current state, the successors
/// `ENABLED <<A>>_v` evaluates `v` on, each with the indices of the variables it
/// leaves unassigned (which keep their values in the state).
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
        side_effects: SideEffects::of(action, defs),
    };
    let mut results = Vec::new();
    let mut run = Run {
        action: None,
        results: &mut results,
        journal: Vec::new(),
        local_operators: Vec::new(),
        instances: 0,
        assigned_paths: Vec::new(),
        fully_assigned: Vec::new(),
        deferred_guards: Vec::new(),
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
        Expr::Var(name) if ctx.side_effects.get() && !rest_is_condition(env, ctx, run) => {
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

fn walk_inner(
    node: &Expr,
    cont: &Cont<'_>,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<()> {
    let primeless = ctx.phase == Phase::Next
        && !matches!(node, Expr::And(_, _))
        && !contains_prime_ref(node, ctx.defs);
    let walks_primeless = primeless
        && ctx.side_effects.get()
        && branches_as_action(node, ctx.defs, &mut Vec::new())
        && branch_runs_side_effect(node, cont, ctx);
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
    if matches!(node, Expr::Or(_, _) | Expr::Exists(_, _, _))
        && every_variable_assigned(env, ctx, run)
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
            for (disjunct, label) in collect_disjuncts_with_labels(node, ctx.defs) {
                match label {
                    Some(name) => walk_named(name, disjunct.as_ref(), cont, env, ctx, run)?,
                    None => walk(disjunct.as_ref(), cont, env, ctx, run)?,
                }
            }
            Ok(())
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
                let args = arguments_of_recursion(name, params, body, args, env, ctx.defs, run);
                let defs = (ctx.defs, ctx.defs);
                if let Some(variables) = ArgumentVariables::of(params, body, &args, env, defs) {
                    let call = Expr::FnCall(name.clone(), variables.args.clone());
                    return variables.inside(env, |env| walk(&call, cont, env, ctx, run));
                }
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
            walk_qualified_call(instance_expr, op, args, cont, env, ctx, run)
        }

        Expr::Exists(var, domain, body) => {
            let dom = eval_set_within_bound(domain, env, ctx.defs)?;
            for val in dom {
                if ctx.satisfied(run) {
                    break;
                }
                walk_with_value(var, val, body, cont, env, ctx, run)?;
            }
            Ok(())
        }

        Expr::Forall(var, domain, body) => {
            let dom = eval_set_within_bound(domain, env, ctx.defs)?;
            let is_read = is_read_by_instance(var, body);
            let items: Vec<Expr> = dom
                .into_iter()
                .map(|val| {
                    let subs = [(var.clone(), Expr::Lit(val))];
                    match is_read {
                        true => applied(body, &subs),
                        false => substitute_expr(body, &subs),
                    }
                })
                .collect();
            let mark = run.journal.len();
            advance(&Cont::Slice(&items, mark, cont), env, ctx, run)
        }

        Expr::Unchanged(vars) => {
            let items: Vec<Expr> = unchanged_parts(vars, ctx.defs)
                .iter()
                .map(UnchangedPart::equation)
                .collect();
            let mark = run.journal.len();
            advance(&Cont::Slice(&items, mark, cont), env, ctx, run)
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
            if let Some((params, op_body)) = let_definition(binding) {
                let mut merged = ctx.defs.clone();
                merged.insert(name.clone(), (params, Arc::new(op_body.clone())));
                let sub_ctx = WalkCtx {
                    vars: ctx.vars,
                    state_keys: ctx.state_keys,
                    defs: &merged,
                    phase: ctx.phase,
                    require_total: ctx.require_total,
                    partial_successors: ctx.partial_successors,
                    side_effects: ctx.side_effects.clone(),
                };
                run.local_operators.push(name.clone());
                let walked = walk(body, cont, env, &sub_ctx, run);
                run.local_operators.pop();
                return walked;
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

        _ => walk_bool(node, cont, env, ctx, run),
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
        };
        let bound = substitute_expr(body, &[(name.clone(), binding.clone())]);
        walk(&bound, cont, env, &ctx, run)
    });
    let (name, previous) = run.journal.pop().expect("journal balanced");
    restore(env, &name, previous);
    walked
}

/// Whether every state variable of the phase is bound as a whole on this
/// branch, so the rest of the action is a condition TLC evaluates as an ordinary
/// boolean: a variable assigned only at some indices (`f'[1] = 1`) is not.
fn every_variable_assigned(env: &Env, ctx: &WalkCtx<'_>, run: &Run<'_>) -> bool {
    ctx.vars.iter().all(|var| {
        let key = ctx.key_for(var);
        env.contains_key(&key)
            && (run.fully_assigned.contains(&key)
                || !run
                    .assigned_paths
                    .iter()
                    .any(|(path_key, _)| *path_key == key))
    })
}

/// Whether a definition reached here is evaluated as a condition whatever it does: TLC
/// generates a state and has assigned every variable. `ENABLED` walks the rest too.
fn rest_is_condition(env: &Env, ctx: &WalkCtx<'_>, run: &Run<'_>) -> bool {
    ctx.require_total && !ctx.partial_successors && every_variable_assigned(env, ctx, run)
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
/// walking it. The parser leaves such a use as a name when it can tell that the definition is
/// a constant. A use that it inlined all the same ([`is_inlined`]) is told by the definition's
/// body, to which it is equal.
fn value_of_definition_used(
    node: &Expr,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &Run<'_>,
) -> Result<Option<bool>> {
    match node {
        Expr::Var(name) if !run.local_operators.contains(name) => match ctx.defs.get(name) {
            Some((params, body))
                if params.is_empty() && !matches!(body.as_ref(), Expr::ReplacedConstant(..)) =>
            {
                value_of_constant(body, env, ctx, run)
            }
            _ => Ok(None),
        },
        Expr::Var(_) => Ok(None),
        _ => {
            let defined = ctx.defs.values().find(|(params, body)| {
                params.is_empty() && body.as_ref() == node && is_inlined(body, ctx.defs)
            });
            match defined {
                Some((_, body)) => value_of_constant(body, env, ctx, run),
                None => Ok(None),
            }
        }
    }
}

/// Whether the parser puts `body` in place of the name it defines although it may be a
/// constant: it does so everywhere if it knows of no side effect, and where it cannot tell,
/// which is when `body` uses an operator of an instance or operators that call each other,
/// of which the first calls one that is not defined yet.
fn is_inlined(body: &Expr, defs: &Definitions) -> bool {
    let calls_back = |name: &Arc<str>| {
        defs.get(name).is_some_and(|(_, called)| {
            refers_through_definitions(called, &Definitions::new(), &|part| {
                called_name(part).is_some_and(|other| {
                    other != name
                        && defs.get(other).is_some_and(|(_, body)| {
                            refers_through_definitions(body, defs, &|part| {
                                called_name(part) == Some(name)
                            })
                        })
                })
            })
        })
    };
    !constants_are_named()
        || refers_through_definitions(body, defs, &|part| {
            matches!(part, Expr::QualifiedCall(..)) || called_name(part).is_some_and(calls_back)
        })
}

/// The operator that `expr` applies to arguments.
fn called_name(expr: &Expr) -> Option<&Arc<str>> {
    match expr {
        Expr::FnCall(name, _) | Expr::CustomOp(name, ..) => Some(name),
        _ => None,
    }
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
        let is_constant = branches_as_action(body, ctx.defs, &mut Vec::new())
            && !varies_in_run(body, ctx.vars, ctx.defs);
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
        ConstantValue::SetsRegister if rest_is_condition(env, ctx, run) => {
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
        Expr::TLCSet(_, _) | Expr::Print(_, _) | Expr::PrintT(_) | Expr::Assert(_, _) => true,
        Expr::QualifiedCall(instance, _, _) => instance_performs_side_effect(instance),
        _ => false,
    })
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
                matches!(
                    expr,
                    Expr::TLCSet(_, _)
                        | Expr::Print(_, _)
                        | Expr::PrintT(_)
                        | Expr::Assert(_, _)
                        | Expr::QualifiedCall(..)
                )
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
            Cont::Nil => break,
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

/// Whether walking `node` in `Next` reaches a `\/` or `\E` in action position:
/// through conjunctions, `\A`, the branches of `IF`/`CASE`, the conclusion of
/// `=>`, `LET`, labels, operator calls and instance operators (assumed to).
fn branches_as_action(node: &Expr, defs: &Definitions, seen: &mut Vec<Arc<str>>) -> bool {
    match node {
        Expr::Or(_, _) | Expr::Exists(_, _, _) | Expr::QualifiedCall(..) => true,
        Expr::And(l, r) | Expr::Let(_, l, r) => {
            branches_as_action(l, defs, seen) || branches_as_action(r, defs, seen)
        }
        Expr::If(_, then_branch, else_branch) => {
            branches_as_action(then_branch, defs, seen)
                || branches_as_action(else_branch, defs, seen)
        }
        Expr::Case(branches) => branches
            .iter()
            .any(|(_, body)| branches_as_action(body, defs, seen)),
        Expr::Forall(_, _, body)
        | Expr::Implies(_, body)
        | Expr::LabeledAction(_, body)
        | Expr::ReplacedConstant(_, body)
        | Expr::DiamondAction(body, _) => branches_as_action(body, defs, seen),
        Expr::Var(name) => definition_branches(name, defs, seen),
        Expr::FnCall(name, args) => {
            args.iter().any(|arg| branches_as_action(arg, defs, seen))
                || definition_branches(name, defs, seen)
        }
        Expr::CustomOp(name, left, right) => {
            branches_as_action(left, defs, seen)
                || branches_as_action(right, defs, seen)
                || definition_branches(name, defs, seen)
        }
        _ => false,
    }
}

fn definition_branches(name: &Arc<str>, defs: &Definitions, seen: &mut Vec<Arc<str>>) -> bool {
    match defs.get(name) {
        Some((_, body)) if !seen.contains(name) => {
            seen.push(name.clone());
            branches_as_action(body, defs, seen)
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
    run.action = Some(match label.contains('$') {
        true => crate::ast::written_name(&label).into(),
        false => label,
    });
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
        Cont::Nil => emit(env, ctx, run),
    }
}

/// Record a successor once the whole relation is discharged. `ENABLED`
/// (`require_total = false`) accepts any partial assignment as a witness.
/// Generating a state (`Next`/`Init`) demands every variable assigned: a
/// variable the action left unbound is a malformed action and a hard error,
/// unless `--allow-unassigned-stutter` opts into treating it as an implicit
/// `UNCHANGED` — only possible in `Next`, where the current value exists.
fn deferred_guards_hold(env: &mut Env, ctx: &WalkCtx<'_>, run: &Run<'_>) -> Result<bool> {
    for guard in &run.deferred_guards {
        if !eval_bool(guard, env, ctx.defs)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn emit(env: &mut Env, ctx: &WalkCtx<'_>, run: &mut Run<'_>) -> Result<()> {
    if !ctx.require_total {
        if !deferred_guards_hold(env, ctx, run)? {
            return Ok(());
        }
        run.results.push(Transition {
            state: env_to_next_state(env, ctx.vars, ctx.state_keys)?,
            action: run.action.clone(),
        });
        return Ok(());
    }

    let missing: Vec<usize> = (0..ctx.state_keys.len())
        .filter(|&i| env.get(&ctx.state_keys[i]).is_none())
        .collect();

    if missing.is_empty() {
        if !deferred_guards_hold(env, ctx, run)? {
            return Ok(());
        }
        run.results.push(Transition {
            state: env_to_next_state(env, ctx.vars, ctx.state_keys)?,
            action: run.action.clone(),
        });
        if ctx.partial_successors {
            run.unassigned.push(Vec::new());
        }
        return check_stop(&[], run);
    }

    if ctx.phase == Phase::Next && (ctx.partial_successors || allow_unassigned_stutter()) {
        for &i in &missing {
            if let Some(current) = env.get(&ctx.vars[i]).cloned() {
                env.insert(ctx.state_keys[i].clone(), current);
            }
        }
        if ctx.state_keys.iter().all(|k| env.get(k).is_some())
            && deferred_guards_hold(env, ctx, run)?
        {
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

    let names = missing
        .iter()
        .map(|&i| ctx.vars[i].to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let action = run
        .action
        .as_ref()
        .map(|a| format!(" in action {a}"))
        .unwrap_or_default();
    Err(EvalError::domain_error(format!(
        "variable(s) not assigned{action}: {names} \
         (pass --allow-unassigned-stutter to treat as UNCHANGED)"
    )))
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

/// Whether a conjunct binds state variable `name` in this phase — a direct
/// assignment (`name' = e`, `name' \in S`), an `UNCHANGED name`, or one inside a
/// conjunction/disjunction/`IF` branch. Used to decide whether a membership over
/// a non-enumerable set can be deferred: it can only be deferred if some sibling
/// will actually bind the variable, otherwise the membership is the sole (and
/// unusable) source and must error where it stands.
fn action_assigns_var(
    expr: &Expr,
    name: &Arc<str>,
    ctx: &WalkCtx<'_>,
    journal: &[(Arc<str>, Option<Value>)],
) -> bool {
    let is_target = |e: &Expr| {
        ctx.assign_target(e, journal)
            .is_some_and(|(n, _)| &n == name)
    };
    match expr {
        Expr::Eq(l, r) => is_target(l) || is_target(r),
        Expr::In(e, _) => is_target(e),
        Expr::And(l, r) | Expr::Or(l, r) => {
            action_assigns_var(l, name, ctx, journal) || action_assigns_var(r, name, ctx, journal)
        }
        Expr::If(_, t, e) => {
            action_assigns_var(t, name, ctx, journal) || action_assigns_var(e, name, ctx, journal)
        }
        Expr::Unchanged(names) => ctx.phase == Phase::Next && names.iter().any(|n| n == name),
        _ => false,
    }
}

fn cont_assigns_var(
    cont: &Cont<'_>,
    name: &Arc<str>,
    ctx: &WalkCtx<'_>,
    journal: &[(Arc<str>, Option<Value>)],
) -> bool {
    let mut current = cont;
    loop {
        match current {
            Cont::Nil => return false,
            Cont::Cons(head, _, tail) => {
                if action_assigns_var(head, name, ctx, journal) {
                    return true;
                }
                current = tail;
            }
            Cont::Slice(items, _, tail) => {
                if items
                    .iter()
                    .any(|e| action_assigns_var(e, name, ctx, journal))
                {
                    return true;
                }
                current = tail;
            }
            Cont::AfterReplacement(_, tail) => current = tail,
        }
    }
}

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
                if cont_assigns_var(cont, &name, ctx, &run.journal)
                    && is_non_enumerable_set_expr(set, env, ctx.defs)?
                {
                    run.deferred_guards.push(node.clone());
                    let result = advance(cont, env, ctx, run);
                    run.deferred_guards.pop();
                    return result;
                }
                let dom = eval_set_within_bound(set, env, ctx.defs)?;
                run.fully_assigned.push(key.clone());
                let mut result = Ok(());
                for val in dom {
                    if ctx.satisfied(run) {
                        break;
                    }
                    env.insert(key.clone(), val);
                    result = advance(cont, env, ctx, run);
                    if result.is_err() {
                        break;
                    }
                }
                run.fully_assigned.pop();
                env.remove(&key);
                return result;
            }
        } else {
            let dom = eval_set_within_bound(set, env, ctx.defs)?;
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

/// Bind `name'` (possibly at a nested key path) to the value of `rhs`, or, if it
/// is already bound, treat the equality as a constraint.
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

    if keys.is_empty() {
        match env.get(&key).cloned() {
            None => {
                env.insert(key.clone(), rhs_val);
                run.fully_assigned.push(key.clone());
                let r = advance(cont, env, ctx, run);
                run.fully_assigned.pop();
                env.remove(&key);
                r
            }
            Some(existing) => {
                let indexed: Vec<Vec<Value>> = run
                    .assigned_paths
                    .iter()
                    .filter(|(k, _)| *k == key)
                    .map(|(_, p)| p.clone())
                    .collect();
                if run.fully_assigned.contains(&key) || indexed.is_empty() {
                    return if values_equal(&existing, &rhs_val)? {
                        advance(cont, env, ctx, run)
                    } else {
                        Ok(())
                    };
                }
                for path in &indexed {
                    if !values_equal(&get_nested(&existing, path)?, &get_nested(&rhs_val, path)?)? {
                        return Ok(());
                    }
                }
                let prev = env.insert(key.clone(), rhs_val);
                run.fully_assigned.push(key.clone());
                let r = advance(cont, env, ctx, run);
                run.fully_assigned.pop();
                restore(env, &key, prev);
                r
            }
        }
    } else {
        let key_vals: Vec<Value> = keys
            .iter()
            .map(|k| eval(k, env, ctx.defs))
            .collect::<Result<_>>()?;

        let already_assigned = run.fully_assigned.contains(&key)
            || run
                .assigned_paths
                .iter()
                .any(|(k, p)| *k == key && *p == key_vals);
        if already_assigned {
            let current = match env.get(&key) {
                Some(v) => get_nested(v, &key_vals)?,
                None => return Ok(()),
            };
            return if values_equal(&current, &rhs_val)? {
                advance(cont, env, ctx, run)
            } else {
                Ok(())
            };
        }

        let base = match env.get(&key).cloned().or_else(|| env.get(name).cloned()) {
            Some(v) => v,
            None => {
                return Err(EvalError::domain_error(format!(
                    "cannot assign an element of `{name}` before `{name}` has a value; \
                     assign the whole variable first"
                )));
            }
        };
        let updated = update_nested_value(&base, &key_vals, rhs_val)?;
        let prev = env.get(&key).cloned();
        env.insert(key.clone(), updated);
        run.assigned_paths.push((key.clone(), key_vals));
        let r = advance(cont, env, ctx, run);
        run.assigned_paths.pop();
        restore(env, &key, prev);
        r
    }
}

/// Resolve an instance operator to `(merged defs, params, body)`, then
/// substitute the call arguments and walk the body as an action.
fn walk_qualified_call(
    instance_expr: &Expr,
    op: &Arc<str>,
    args: &[Expr],
    cont: &Cont<'_>,
    env: &mut Env,
    ctx: &WalkCtx<'_>,
    run: &mut Run<'_>,
) -> Result<()> {
    use super::global_state::RESOLVED_INSTANCES;

    let resolved: Option<(Definitions, Vec<Arc<str>>, Arc<Expr>)> = match instance_expr {
        Expr::Var(instance_name) => RESOLVED_INSTANCES.with(|r| {
            let instances = r.borrow();
            let instance_defs = instances.get(instance_name)?;
            let (params, body) = instance_defs.get(op)?;
            Some((instance_defs.clone(), params.clone(), body.clone()))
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
                    Some((instance_defs, params, body))
                },
            )
        }
        _ => None,
    };

    let (Some((instance_defs, params, body)), Expr::Var(alias) | Expr::FnCall(alias, _)) =
        (resolved, instance_expr)
    else {
        let fallback =
            Expr::QualifiedCall(Box::new(instance_expr.clone()), op.clone(), args.to_vec());
        return walk_bool(&fallback, cont, env, ctx, run);
    };

    if params.len() != args.len() {
        let fallback =
            Expr::QualifiedCall(Box::new(instance_expr.clone()), op.clone(), args.to_vec());
        return walk_bool(&fallback, cont, env, ctx, run);
    }

    let merged = super::with_instance_definitions(ctx.defs, alias, &instance_defs);
    let defs = (ctx.defs, &merged);
    let args = arguments_of_call(&params, &body, args, env, defs);
    if let Some(variables) = ArgumentVariables::of(&params, &body, &args, env, defs) {
        let args = variables.args.clone();
        return variables.inside(env, |env| {
            walk_qualified_call(instance_expr, op, &args, cont, env, ctx, run)
        });
    }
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

    let sub_ctx = WalkCtx {
        vars: ctx.vars,
        state_keys: ctx.state_keys,
        defs: &merged,
        phase: ctx.phase,
        require_total: ctx.require_total,
        partial_successors: ctx.partial_successors,
        side_effects: ctx.side_effects.clone(),
    };
    let arguments: Vec<Expr> = match instance_expr {
        Expr::FnCall(_, instance_args) => instance_args.iter().chain(args).cloned().collect(),
        _ => args.to_vec(),
    };
    let body = Arc::new(bound_body);
    run.instances += 1;
    let walked = in_call(None, &arguments, env, run, |env, run| {
        let value = match args.is_empty() && sub_ctx.side_effects.get() {
            true => value_of_constant(&body, env, &sub_ctx, run)?,
            false => None,
        };
        match value {
            Some(true) => advance(cont, env, &sub_ctx, run),
            Some(false) => Ok(()),
            None => walk(&body, cont, env, &sub_ctx, run),
        }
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
/// here, stays an expression.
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
        return arguments_of_call(params, body, args, env, (defs, defs));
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
/// discharged in its own.
fn in_call(
    name: Option<&Arc<str>>,
    args: &[Expr],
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
        .filter(|bound| args.iter().any(|arg| expr_references(arg, bound)))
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

/// If `expr` is a bare state variable, or an indexed access rooted at one,
/// return its base name and key path — the `Init`-phase assignment target.
fn init_target(expr: &Expr, vars: &[Arc<str>]) -> Option<(Arc<str>, Vec<Expr>)> {
    key_path_target(expr, &|e| match e {
        Expr::Var(name) if vars.contains(name) => Some(name.clone()),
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
/// `getPrimedVar` follows it. A name a quantifier binds in the lexical scope
/// ([`lexically_bound`]) is never a definition: `y' = 2` under `\E y \in S` is
/// no assignment.
fn prime_target(
    expr: &Expr,
    vars: &[Arc<str>],
    defs: &Definitions,
    journal: &[(Arc<str>, Option<Value>)],
) -> Option<(Arc<str>, Vec<Expr>)> {
    key_path_target(expr, &|e| match e {
        Expr::Prime(name) if !vars.contains(name) && lexically_bound(journal, name) => None,
        _ => primed_variable(e, vars, defs),
    })
}

/// The state variable `expr` assigns when it is primed: `x'` for a state
/// variable `x`, or a primed definition without parameters (`Op'`, `I!Op'`,
/// `I!K!Op'`) whose body stands for one ([`DefinedVariable::follow`]).
pub(crate) fn primed_variable(
    expr: &Expr,
    vars: &[Arc<str>],
    defs: &Definitions,
) -> Option<Arc<str>> {
    let resolver = DefinedVariable { vars, defs };
    match expr {
        Expr::Prime(name) if vars.contains(name) => Some(name.clone()),
        Expr::Prime(name) => {
            resolver.follow(&Expr::Var(name.clone()), &Scope::Root, &[], &mut Vec::new())
        }
        other => crate::substitution::primed_call(other)
            .and_then(|call| resolver.follow(call, &Scope::Root, &[], &mut Vec::new())),
    }
}

/// The definitions a name read in a followed definition body refers to: those
/// the walk sees, or the substituted definitions of a named instance.
#[derive(Clone, PartialEq)]
enum Scope {
    Root,
    Instance(Arc<str>),
}

/// Follows a definition without parameters to the state variable its body
/// stands for, resolving every name in the scope it is read in.
struct DefinedVariable<'a> {
    vars: &'a [Arc<str>],
    defs: &'a Definitions,
}

impl DefinedVariable<'_> {
    /// The state variable `expr` stands for, read in `scope` under the `LET`
    /// names `lets` (innermost last, with the value each binds, none for an
    /// operator with parameters or a function): a state variable, a `LET` name
    /// whose value does, a definition without parameters of `scope` or an
    /// instance operator without parameters (`I!Op`, `I!J!Op`, its body read in
    /// the instance) whose body does, or a `LET` whose body does. A
    /// parameterized instance `P(a)!Op` stands for no variable, as in TLC.
    fn follow(
        &self,
        expr: &Expr,
        scope: &Scope,
        lets: &[(Arc<str>, Option<Expr>)],
        followed: &mut Vec<(Scope, Arc<str>)>,
    ) -> Option<Arc<str>> {
        let (definition_scope, name) = match expr {
            Expr::Var(name) => {
                if let Some(index) = lets.iter().rposition(|(bound, _)| bound == name) {
                    let value = lets[index].1.as_ref()?;
                    return self.follow(value, scope, &lets[..index], followed);
                }
                if self.vars.contains(name) {
                    return Some(name.clone());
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
                        Some(value.clone())
                    }
                    Some(_) => None,
                    None => Some(binding.as_ref().clone()),
                };
                let mut inner = lets.to_vec();
                inner.push((bound.clone(), value));
                return self.follow(body, scope, &inner, followed);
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
        followed.push((definition_scope, name));
        self.follow(&body, &body_scope, &[], followed)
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
