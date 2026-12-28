use super::Definitions;
use super::ast_utils::{
    collect_conjuncts, collect_disjuncts_with_labels, contains_prime_ref, format_expr_brief,
    infer_action_name,
};
use super::candidates::{CandidateDependencies, candidate_dependencies, infer_all_candidates};
use super::compare::{OnMismatch, with_on_mismatch};
use super::core::{STACK_GROWTH, STACK_RED_ZONE};
use super::error::{EvalError, Result};
#[cfg(feature = "profiling")]
use super::global_state::PROFILING_STATS;
use super::global_state::{
    action_infinite_sets, note_enumeration_refused, remember_walked_in_order, walked_in_order,
    without_effects,
};
use super::helpers::{eval_bool, eval_elements};
use super::walk::Observer;
use crate::ast::{Env, Expr, GuardEval, State, Transition, Value};
use crate::shared_values::HashesValues;
use indexmap::IndexSet;
use std::ops::ControlFlow;
use std::sync::Arc;
#[cfg(feature = "profiling")]
use std::time::Instant;

pub(crate) fn extract_guards_for_action(
    next: &Expr,
    env: &mut Env,
    defs: &Definitions,
    action: Option<&Arc<str>>,
) -> Result<Vec<GuardEval>> {
    let disjuncts = collect_disjuncts_with_labels(next, defs);

    for (disjunct, label) in &disjuncts {
        let matches = match (action, label) {
            (Some(a), Some(l)) => a == l,
            (None, None) => true,
            _ => false,
        };

        if matches {
            return extract_guards_from_expr(disjunct, env, defs);
        }
    }

    extract_guards_from_expr(next, env, defs)
}

fn extract_guards_from_expr(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Vec<GuardEval>> {
    let mut guards = Vec::new();
    let conjuncts = collect_conjuncts(expr);

    for conjunct in conjuncts {
        if !contains_prime_ref(conjunct, defs) {
            let expr_str = format_expr_brief(conjunct);
            let result = eval_bool(conjunct, env, defs).unwrap_or(false);

            guards.push(GuardEval {
                expression: expr_str,
                result,
                bindings: Vec::new(),
            });
        }
    }

    Ok(guards)
}

/// What an engine generated and the error that kept it from generating the rest. TLC checks
/// each state when it is generated, so what was `found` counts before the `error`.
pub(crate) struct Generated<T> {
    pub found: T,
    pub error: Option<EvalError>,
}

impl<T> Generated<T> {
    pub(super) fn into_result(self) -> Result<T> {
        match self.error {
            None => Ok(self.found),
            Some(error) => Err(error),
        }
    }

    pub(crate) fn map<U>(self, convert: impl FnOnce(T) -> U) -> Generated<U> {
        Generated {
            found: convert(self.found),
            error: self.error,
        }
    }
}

pub struct Successors {
    pub transitions: Vec<Transition>,
    pub first_generated_at: Vec<usize>,
    pub generated: usize,
}

impl Successors {
    fn distinct(generated: Vec<Transition>) -> Self {
        let count = generated.len();
        let mut transitions: IndexSet<Transition, HashesValues> =
            IndexSet::with_capacity_and_hasher(count, HashesValues::default());
        let mut first_generated_at = Vec::with_capacity(count);
        for (position, transition) in generated.into_iter().enumerate() {
            if transitions.insert(transition) {
                first_generated_at.push(position);
            }
        }
        Successors {
            transitions: transitions.into_iter().collect(),
            first_generated_at,
            generated: count,
        }
    }

    fn all(generated: Vec<Transition>) -> Self {
        Successors {
            first_generated_at: (0..generated.len()).collect(),
            generated: generated.len(),
            transitions: generated,
        }
    }
}

pub(crate) fn next_states_impl(
    next: &Expr,
    base_env: &mut Env,
    vars: &[Arc<str>],
    primed_vars: &[Arc<str>],
    defs: &Definitions,
    observe: Option<Observer<'_>>,
) -> Generated<Successors> {
    let successors = next_states_dispatch(next, base_env, vars, primed_vars, defs, observe);
    #[cfg(debug_assertions)]
    if successors.error.is_none() {
        debug_assert_successors_satisfy_next(
            next,
            base_env,
            primed_vars,
            defs,
            &successors.found.transitions,
        );
    }
    successors
}

/// In debug builds, every emitted successor must actually satisfy the next-state
/// relation: binding its primed values into the current state and evaluating
/// `Next` must yield `true`. This catches an engine fabricating a successor the
/// relation forbids — the failure mode that turns a real violation into a false
/// pass or a bogus counterexample. Compiled out of release builds. Skipped when
/// evaluating `Next` once more could be observed (`TLCSet`, `Print`, `TLCGet`,
/// ...), so that a debug build checks the same behaviors as a release build.
#[cfg(debug_assertions)]
fn debug_assert_successors_satisfy_next(
    next: &Expr,
    base_env: &mut Env,
    primed_vars: &[Arc<str>],
    defs: &Definitions,
    results: &[Transition],
) {
    if super::ast_utils::evaluation_is_observable(next, defs) {
        return;
    }
    for transition in results {
        for (i, primed) in primed_vars.iter().enumerate() {
            if let Some(val) = transition.state.values.get(i) {
                base_env.insert(primed.clone(), val.clone());
            }
        }
        let holds = eval_with_candidates(next, base_env, defs);
        for primed in primed_vars {
            base_env.remove(primed);
        }
        debug_assert!(
            matches!(holds, Ok(true)),
            "engine emitted a successor that does not satisfy Next: {:?} (eval = {holds:?})",
            transition.state.values
        );
    }
}

fn next_states_dispatch(
    next: &Expr,
    base_env: &mut Env,
    vars: &[Arc<str>],
    primed_vars: &[Arc<str>],
    defs: &Definitions,
    observe: Option<Observer<'_>>,
) -> Generated<Successors> {
    let effective = resolve_next(next, defs);
    let ctx = EnumCtx {
        relation: effective,
        vars,
        primed_vars,
        defs,
    };

    if super::walk::walk_enabled() || matches!(observe, Some(Observer::OfEach(_))) {
        return walk_next_states(effective, base_env, &ctx, observe);
    }

    if walked_in_order(effective) {
        return walk_next_states(effective, base_env, &ctx, observe);
    }
    let (inferred, seen) = without_effects(|| infer_next_states(effective, base_env, &ctx));
    if !super::ast_utils::needs_walk_in_order(effective, defs, seen)
        && !(observe.is_some() && (seen.register_read || seen.stats_read))
        && let Ok(found) = inferred
    {
        return Generated { found, error: None };
    }
    for primed in primed_vars {
        base_env.remove(primed);
    }
    remember_walked_in_order(effective);
    walk_next_states(effective, base_env, &ctx, observe)
}

fn infer_next_states(
    effective: &Expr,
    base_env: &mut Env,
    ctx: &EnumCtx<'_>,
) -> Result<Successors> {
    let defs = ctx.defs;
    if let Expr::Exists(_, _, _) = effective {
        let action = infer_action_name(effective, defs);
        let mut results = Vec::new();
        expand_and_enumerate(effective, base_env, ctx, action, &mut results)?;
        return Ok(Successors::distinct(results));
    }
    if let Expr::Or(_, _) = effective {
        let disjuncts = collect_disjuncts_with_labels(effective, defs);
        let mut results = Vec::new();
        for (disjunct, action) in &disjuncts {
            let disjunct = disjunct.as_ref();
            if let Expr::Exists(_, _, _) = disjunct {
                expand_and_enumerate(disjunct, base_env, ctx, action.clone(), &mut results)?;
            } else {
                enumerate_next(disjunct, base_env, ctx, action.clone(), &mut results)?;
            }
        }
        return Ok(Successors::distinct(results));
    }

    let mut results = Vec::new();
    if let Expr::LabeledAction(_, _) = effective {
        expand_and_enumerate(effective, base_env, ctx, None, &mut results)?;
        return Ok(Successors::distinct(results));
    }
    let action = infer_action_name(effective, defs);
    enumerate_next(effective, base_env, ctx, action, &mut results)?;
    Ok(Successors::all(results))
}

/// Walker engine: split the relation into labelled top-level
/// disjuncts for action attribution, then walk each one. The walker handles all
/// nested structure (`\E`, `\/`, `\in`, IF/CASE, dependent assignments) itself.
fn walk_next_states(
    effective: &Expr,
    env: &mut Env,
    ctx: &EnumCtx<'_>,
    observe: Option<Observer<'_>>,
) -> Generated<Successors> {
    use super::walk::{Phase, SideEffects, WalkCtx, walk_next};
    let wctx = WalkCtx {
        vars: ctx.vars,
        state_keys: ctx.primed_vars,
        defs: ctx.defs,
        phase: Phase::Next,
        require_total: true,
        partial_successors: false,
        side_effects: SideEffects::known(super::global_state::action_side_effects(
            effective,
            || {
                super::global_state::constants_are_named()
                    && super::walk::performs_side_effect(effective, ctx.defs)
            },
        )),
        keeps_expansions: crate::substitution::is_context_free(),
    };
    let mut results = Vec::new();
    let stop_at = observe.map(Observer::stop_at);
    let part = wctx.part(effective);
    let error =
        super::walk::visit_disjuncts(effective, part.as_deref(), ctx.defs, |disjunct, action| {
            match walk_next(disjunct, env, &wctx, action, &mut results, stop_at)? {
                true => Ok(ControlFlow::Break(())),
                false => Ok(ControlFlow::Continue(())),
            }
        })
        .err();
    Generated {
        found: Successors::distinct(results),
        error,
    }
}

fn resolve_next<'a>(expr: &'a Expr, defs: &'a Definitions) -> &'a Expr {
    if let Expr::FnCall(name, args) = expr
        && args.is_empty()
        && let Some((params, body)) = defs.get(name)
        && params.is_empty()
    {
        return resolve_next(body, defs);
    }
    expr
}

fn expand_and_enumerate(
    expr: &Expr,
    env: &mut Env,
    ctx: &EnumCtx<'_>,
    action: Option<Arc<str>>,
    results: &mut Vec<Transition>,
) -> Result<()> {
    stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || {
        expand_and_enumerate_inner(expr, env, ctx, action, results)
    })
}

fn expand_and_enumerate_inner(
    expr: &Expr,
    env: &mut Env,
    ctx: &EnumCtx<'_>,
    action: Option<Arc<str>>,
    results: &mut Vec<Transition>,
) -> Result<()> {
    match expr {
        Expr::Exists(var, domain, body) => {
            let dom = eval_elements(domain, env, ctx.defs)?;
            let var = var.clone();
            let expanded = dom.into_iter().try_for_each(|val| {
                env.insert(var.clone(), val);
                expand_and_enumerate(body, env, ctx, action.clone(), results)
            });
            env.remove(&var);
            expanded
        }
        Expr::Or(_, _) | Expr::LabeledAction(_, _) => {
            let disjuncts = collect_disjuncts_with_labels(expr, ctx.defs);
            for (disjunct, sub_action) in &disjuncts {
                let disjunct = disjunct.as_ref();
                let effective_action = sub_action.clone().or(action.clone());
                if let Expr::Exists(_, _, _) = disjunct {
                    expand_and_enumerate(disjunct, env, ctx, effective_action, results)?;
                } else {
                    enumerate_next(disjunct, env, ctx, effective_action, results)?;
                }
            }
            Ok(())
        }
        _ => enumerate_next(expr, env, ctx, action, results),
    }
}

/// Whether the conjuncts of `expr` without primed variables hold. TLC takes the conjuncts
/// from left to right, so one before a FALSE one may need the elements of an infinite set,
/// as in `x' \in Nat /\ x = 5`: when one with a primed variable comes before it and the
/// relation or `Init` names such a set anywhere, the relation is left to the walker
/// (`needs_walk_in_order`).
fn guards_hold(expr: &Expr, env: &mut Env, ctx: &EnumCtx<'_>) -> Result<bool> {
    let mut follows_primed = false;
    for conjunct in collect_conjuncts(expr) {
        if contains_prime_ref(conjunct, ctx.defs) {
            follows_primed = true;
        } else if !eval_bool(conjunct, env, ctx.defs)? {
            let names_infinite_set =
                || super::ast_utils::names_infinite_set(ctx.relation, env, ctx.defs);
            if follows_primed && action_infinite_sets(ctx.relation, names_infinite_set) {
                note_enumeration_refused();
            }
            return Ok(false);
        }
    }
    Ok(true)
}

struct EnumCtx<'a> {
    relation: &'a Expr,
    vars: &'a [Arc<str>],
    primed_vars: &'a [Arc<str>],
    defs: &'a Definitions,
}

fn enumerate_next(
    next: &Expr,
    env: &mut Env,
    ctx: &EnumCtx<'_>,
    action: Option<Arc<str>>,
    results: &mut Vec<Transition>,
) -> Result<()> {
    #[cfg(feature = "profiling")]
    let _start = Instant::now();

    let result = enumerate_next_with_refinement(next, env, ctx, action, results);

    #[cfg(feature = "profiling")]
    PROFILING_STATS.with(|s| {
        let mut stats = s.borrow_mut();
        stats.enumerate_next_time_ns += _start.elapsed().as_nanos();
        stats.enumerate_next_calls += 1;
    });

    result
}

fn enumerate_next_with_refinement(
    next: &Expr,
    env: &mut Env,
    ctx: &EnumCtx<'_>,
    action: Option<Arc<str>>,
    results: &mut Vec<Transition>,
) -> Result<()> {
    if !guards_hold(next, env, ctx)? {
        return Ok(());
    }

    let mut all_candidates = infer_all_candidates(next, env, ctx.vars, ctx.defs, true)?;

    let dependencies = candidate_dependencies(next, ctx.vars, ctx.defs);
    if !dependencies.read.is_empty() || !dependencies.copied.is_empty() {
        let mut iterations = 0;
        let mut changed = true;
        while changed && iterations < ctx.vars.len() {
            iterations += 1;
            let refined = refined_candidates(next, env, ctx, &all_candidates, &dependencies)?;
            changed = dependencies
                .variables()
                .any(|variable| refined[variable].len() != all_candidates[variable].len());
            all_candidates = refined;
        }
    }

    enumerate_combinations(next, env, ctx, 0, &all_candidates, &action, results)
}

/// One refinement pass: the candidates inferred with the variables that a candidate reads bound to each combination of their current candidates, joined with the
/// current ones, so one that depends on another primed variable (`y' = 2 * x'` with
/// `x' \in {1, 2}`) is found for every value that variable may take. Candidates
/// only over-approximate; [`enumerate_combinations`] keeps the combinations that
/// satisfy the action.
fn refined_candidates(
    next: &Expr,
    env: &mut Env,
    ctx: &EnumCtx<'_>,
    current: &[Vec<Value>],
    dependencies: &CandidateDependencies,
) -> Result<Vec<Vec<Value>>> {
    let choices: Vec<(&Arc<str>, &[Value])> = dependencies
        .read
        .iter()
        .map(|&variable| (&ctx.primed_vars[variable], current[variable].as_slice()))
        .collect();
    let mut refined: Vec<IndexSet<Value>> = current
        .iter()
        .map(|known| known.iter().cloned().collect())
        .collect();
    if !choices.is_empty() {
        infer_under_bindings(next, env, ctx, &choices, &mut refined)?;
    }
    for &(left, right) in &dependencies.copied {
        let shared: IndexSet<Value> = refined[left].union(&refined[right]).cloned().collect();
        refined[left].extend(shared.iter().cloned());
        refined[right].extend(shared);
    }
    for (primed, _) in choices {
        env.remove(primed);
    }
    Ok(refined
        .into_iter()
        .map(|known| known.into_iter().collect())
        .collect())
}

fn infer_under_bindings(
    next: &Expr,
    env: &mut Env,
    ctx: &EnumCtx<'_>,
    choices: &[(&Arc<str>, &[Value])],
    refined: &mut [IndexSet<Value>],
) -> Result<()> {
    let Some(((primed, candidates), others)) = choices.split_first() else {
        let inferred = infer_all_candidates(next, env, ctx.vars, ctx.defs, false)?;
        for (known, found) in refined.iter_mut().zip(inferred) {
            known.extend(found);
        }
        return Ok(());
    };
    if candidates.is_empty() {
        env.remove(primed);
        return infer_under_bindings(next, env, ctx, others, refined);
    }
    for candidate in *candidates {
        env.insert((*primed).clone(), candidate.clone());
        infer_under_bindings(next, env, ctx, others, refined)?;
    }
    Ok(())
}

fn enumerate_combinations(
    next: &Expr,
    env: &mut Env,
    ctx: &EnumCtx<'_>,
    idx: usize,
    all_candidates: &[Vec<Value>],
    action: &Option<Arc<str>>,
    results: &mut Vec<Transition>,
) -> Result<()> {
    if idx >= ctx.vars.len() {
        if eval_with_candidates(next, env, ctx.defs)? {
            results.push(Transition {
                state: next_state_keeping_unassigned(env, ctx)?,
                action: action.clone(),
            });
        }
        return Ok(());
    }

    let primed = &ctx.primed_vars[idx];
    if all_candidates[idx].is_empty() {
        env.remove(primed);
        return enumerate_combinations(next, env, ctx, idx + 1, all_candidates, action, results);
    }
    for candidate in &all_candidates[idx] {
        env.insert(primed.clone(), candidate.clone());
        enumerate_combinations(next, env, ctx, idx + 1, all_candidates, action, results)?;
    }
    env.remove(primed);

    Ok(())
}

/// The successor `env` binds, with each variable the action leaves unassigned
/// (its primed name unbound, so reading it is an error, as in TLC) at its
/// current value.
fn next_state_keeping_unassigned(env: &Env, ctx: &EnumCtx<'_>) -> Result<State> {
    let values = ctx
        .vars
        .iter()
        .zip(ctx.primed_vars)
        .filter_map(|(var, primed)| env.get(primed).or_else(|| env.get(var)).cloned())
        .collect();
    super::infinite_sets::state_of(ctx.vars, values)
}

/// `next` with its primed variables bound to candidate successor values, which
/// it may compare with values of another kind where TLC, assigning them, does not.
fn eval_with_candidates(next: &Expr, env: &mut Env, defs: &Definitions) -> Result<bool> {
    with_on_mismatch(OnMismatch::False, || eval_bool(next, env, defs))
}
