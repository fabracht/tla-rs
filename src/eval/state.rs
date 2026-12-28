use super::Definitions;
use super::enumerate::{Generated, Successors, extract_guards_for_action, next_states_impl};
use super::error::{EvalError, Result};
#[cfg(feature = "profiling")]
use super::global_state::PROFILING_STATS;
use super::walk::{Observed, Observer};
use crate::ast::{Env, Expr, State, Transition, TransitionWithGuards, Value};
use std::sync::Arc;
#[cfg(feature = "profiling")]
use std::time::Instant;

pub fn make_primed_names(vars: &[Arc<str>]) -> Vec<Arc<str>> {
    vars.iter().map(|v| crate::intern::primed_name(v)).collect()
}

pub fn next_states(
    next: &Expr,
    current: &State,
    vars: &[Arc<str>],
    primed_vars: &[Arc<str>],
    env: &mut Env,
    defs: &Definitions,
) -> Result<Vec<Transition>> {
    generate_next_states(next, current, vars, primed_vars, env, defs)
        .map(|successors| successors.transitions)
}

pub fn generate_next_states(
    next: &Expr,
    current: &State,
    vars: &[Arc<str>],
    primed_vars: &[Arc<str>],
    env: &mut Env,
    defs: &Definitions,
) -> Result<Successors> {
    observed_next_states(next, current, vars, primed_vars, env, defs, None).into_result()
}

/// The successors of `current`, in the order they are produced, asking
/// `observe` about them as they are produced, which can leave one out or end the search
/// for more. With an error they are the ones produced before it.
pub(crate) fn observed_next_states(
    next: &Expr,
    current: &State,
    vars: &[Arc<str>],
    primed_vars: &[Arc<str>],
    env: &mut Env,
    defs: &Definitions,
    observe: Option<Observer<'_>>,
) -> Generated<Successors> {
    #[cfg(feature = "profiling")]
    let _start = Instant::now();

    for (i, var) in vars.iter().enumerate() {
        if let Some(val) = current.values.get(i) {
            env.insert(var.clone(), val.clone());
        }
    }

    let result = super::global_state::with_state_vars(vars, || {
        next_states_impl(next, env, vars, primed_vars, defs, observe)
    });

    for var in vars {
        env.remove(var);
    }

    #[cfg(feature = "profiling")]
    PROFILING_STATS.with(|s| {
        let mut stats = s.borrow_mut();
        stats.next_states_time_ns += _start.elapsed().as_nanos();
        stats.next_states_calls += 1;
    });

    result
}

pub fn next_states_with_guards(
    next: &Expr,
    current: &State,
    vars: &[Arc<str>],
    primed_vars: &[Arc<str>],
    env: &mut Env,
    defs: &Definitions,
) -> Result<Vec<TransitionWithGuards>> {
    for (i, var) in vars.iter().enumerate() {
        if let Some(val) = current.values.get(i) {
            env.insert(var.clone(), val.clone());
        }
    }

    let result = super::global_state::with_state_vars(vars, || {
        next_states_with_guards_impl(next, env, vars, primed_vars, defs)
    });

    for var in vars {
        env.remove(var);
    }

    result
}

fn next_states_with_guards_impl(
    next: &Expr,
    base_env: &mut Env,
    vars: &[Arc<str>],
    primed_vars: &[Arc<str>],
    defs: &Definitions,
) -> Result<Vec<TransitionWithGuards>> {
    let successors =
        next_states_impl(next, base_env, vars, primed_vars, defs, None).into_result()?;

    let mut results = Vec::new();
    for transition in successors.transitions {
        for (primed, val) in primed_vars.iter().zip(&transition.state.values) {
            base_env.insert(primed.clone(), val.clone());
        }

        let guards = extract_guards_for_action(next, base_env, defs, transition.action.as_ref())?;

        for primed in primed_vars {
            base_env.remove(primed);
        }

        results.push(TransitionWithGuards {
            transition,
            guards,
            parameter_bindings: Vec::new(),
        });
    }

    Ok(results)
}

/// The environment `ENABLED` evaluates its action in: the identifiers in `scope`
/// (constants, and the bound variables and operator parameters around `ENABLED`),
/// the variables of `current`, and no primed variable, since `ENABLED` binds them.
fn enabled_env(current: &State, vars: &[Arc<str>], scope: &Env) -> (Env, Vec<Arc<str>>) {
    let primed_vars = make_primed_names(vars);
    let mut env = scope.clone();
    for (var, primed) in vars.iter().zip(&primed_vars) {
        env.remove(primed);
        env.remove(var);
    }
    for (var, val) in vars.iter().zip(&current.values) {
        env.insert(var.clone(), val.clone());
    }
    (env, primed_vars)
}

/// `ENABLED <<A>>_v` in `current`: does some `A` step from it change `v`? As in TLC,
/// `v` is evaluated on each successor `A` produces, which may leave a variable
/// unassigned only if `v` does not depend on it. `scope` holds the identifiers in
/// scope, as for [`is_action_enabled`].
pub fn is_angle_action_enabled(
    action: &Expr,
    subscript: &Expr,
    current: &State,
    vars: &[Arc<str>],
    scope: &Env,
    defs: &Definitions,
) -> Result<bool> {
    let (mut env, primed_vars) = enabled_env(current, vars, scope);
    angle_action_enabled_in(action, subscript, vars, &primed_vars, &mut env, defs)
}

/// [`is_angle_action_enabled`] in an environment the caller prepared: it binds the
/// variables of `current` and the identifiers in scope, and no primed variable. The
/// walk stops at the first successor that changes `v`, as TLC's does, so a branch
/// of `A` after it is not evaluated; each successor before it was tested and did
/// not change `v`, so the last one decides.
pub(crate) fn angle_action_enabled_in(
    action: &Expr,
    subscript: &Expr,
    vars: &[Arc<str>],
    primed_vars: &[Arc<str>],
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
    let before = super::eval(subscript, env, defs)?;
    let outer = std::cell::RefCell::new(env.clone());
    let changes_subscript = |successor: &State, unassigned: &[usize]| {
        let mut scope = outer.borrow_mut();
        let saved: Vec<Option<Value>> = vars.iter().map(|var| scope.get(var).cloned()).collect();
        for (index, (var, val)) in vars.iter().zip(&successor.values).enumerate() {
            if unassigned.contains(&index) {
                scope.remove(var);
            } else {
                scope.insert(var.clone(), val.clone());
            }
        }
        let after = super::eval(subscript, &mut scope, defs);
        for (var, value) in vars.iter().zip(saved) {
            match value {
                Some(value) => scope.insert(var.clone(), value),
                None => scope.remove(var),
            };
        }
        let after = after.map_err(|error| {
            if unassigned.is_empty() {
                return error;
            }
            let names: Vec<std::borrow::Cow<'_, str>> = unassigned
                .iter()
                .map(|&i| crate::substitution::InstanceAbstraction::written_variable(&vars[i]))
                .collect();
            EvalError::domain_error(format!(
                "the action of ENABLED <<A>>_v (or of WF_v(A) / SF_v(A)) leaves {} unassigned, \
                 but the subscript v depends on it: {error}",
                names.join(", ")
            ))
        })?;
        Ok(after != before)
    };
    let successors = super::walk::walk_action_successors(
        action,
        env,
        vars,
        primed_vars,
        defs,
        &|transition: &crate::ast::Transition, unassigned: &[usize]| {
            let changes = changes_subscript(&transition.state, unassigned)?;
            Ok(if changes {
                Observed::Stop
            } else {
                Observed::Keep
            })
        },
    )?;
    match successors.last() {
        Some((successor, unassigned)) => changes_subscript(successor, unassigned),
        None => Ok(false),
    }
}

/// `ENABLED A` in `current`: does `A` have a successor from it? `scope` holds the
/// identifiers in scope: the constants, and the bound variables and operator
/// parameters `A` may refer to.
pub fn is_action_enabled(
    action: &Expr,
    current: &State,
    vars: &[Arc<str>],
    scope: &Env,
    defs: &Definitions,
) -> Result<bool> {
    let (mut base_env, primed_vars) = enabled_env(current, vars, scope);
    super::walk::walk_action_enabled(action, &mut base_env, vars, &primed_vars, defs)
}

pub(crate) fn bind_state(env: &mut Env, names: &[Arc<str>], state: &State) {
    for (name, value) in names.iter().zip(&state.values) {
        env.insert(name.clone(), value.clone());
    }
}

pub fn state_to_env(state: &State, vars: &[Arc<str>]) -> Env {
    vars.iter()
        .zip(state.values.iter())
        .map(|(var, val)| (var.clone(), val.clone()))
        .collect()
}

pub(crate) fn env_to_next_state(
    env: &Env,
    vars: &[Arc<str>],
    primed_vars: &[Arc<str>],
) -> Result<State> {
    let mut values = Vec::with_capacity(vars.len());
    for primed in primed_vars {
        if let Some(val) = env.get(primed) {
            values.push(val.clone());
        }
    }
    super::infinite_sets::state_of(vars, values)
}
