//! Arguments of a call that are evaluated once, at their first use, as in TLC: the walker writes
//! an argument out for its parameter, so one that makes a random choice or runs a side effect
//! would do so at each use. An argument that is a step of the action, such as `p` in
//! `Op(p) == p /\ x' = 1`, is walked as the action it is, unless an earlier use gave its value.

use super::ast_utils::{is_operator_reference, reaches_primed};
use super::search_reads::varies_within_step;
use super::{Definitions, Env};
use crate::ast::{Expr, Value};
use std::borrow::Cow;
use std::cell::RefCell;
use std::sync::Arc;

/// The name of the `LET` that stands for such an argument: it binds the place of its value.
const ONCE: &str = "$once";

thread_local! {
    static VALUES: RefCell<Vec<Option<Kept>>> = const { RefCell::new(Vec::new()) };
}

/// The value of an argument, and the values that the variables had when it was evaluated. As in
/// TLC, a value is of no use where one of them has another value or none: the choice made in one
/// branch of an action, after an assignment, is not that of the next branch.
#[derive(Clone)]
struct Kept {
    value: Value,
    assigned: Vec<(Arc<str>, Value)>,
}

impl Kept {
    fn is_for(&self, env: &Env) -> bool {
        self.assigned
            .iter()
            .all(|(name, value)| env.get(name) == Some(value))
    }
}

fn assigned_in(env: &Env) -> Vec<(Arc<str>, Value)> {
    super::global_state::state_vars_in_scope()
        .unwrap_or_default()
        .into_iter()
        .flat_map(|var| [crate::intern::primed_name(&var), var])
        .filter_map(|name| env.get(&name).cloned().map(|value| (name, value)))
        .collect()
}

/// The places of the arguments of one call, given back when it is dropped.
pub(super) struct Places {
    before: usize,
}

impl Drop for Places {
    fn drop(&mut self) {
        VALUES.with(|values| values.borrow_mut().truncate(self.before));
    }
}

/// Whether `arg` may have another value, or an effect again, at its next use.
pub(super) fn may_vary(arg: &Expr, defs: &Definitions) -> bool {
    let is_plain = match arg {
        Expr::Lit(_) => true,
        Expr::Var(name) => !defs.contains_key(name),
        _ => false,
    };
    !is_plain && varies_within_step(arg, defs)
}

/// `args` of a call of `body`, each that [`may_vary`] made one that is evaluated once, unless it
/// is an operator or belongs to a parameter that `body` primes. The arguments
/// are read with the first definitions and `body` with the second.
pub(super) fn evaluated_once<'a>(
    params: &[Arc<str>],
    body: &Expr,
    args: Cow<'a, [Expr]>,
    env: &Env,
    (defs, body_defs): (&Definitions, &Definitions),
) -> (Cow<'a, [Expr]>, Places) {
    let places = Places {
        before: VALUES.with(|values| values.borrow().len()),
    };
    let is_once = |(param, arg): (&Arc<str>, &Expr)| {
        may_vary(arg, defs)
            && !is_operator_reference(arg, env, defs)
            && !reaches_primed(body, std::slice::from_ref(param), body_defs)
    };
    let once: Vec<bool> = params.iter().zip(args.iter()).map(is_once).collect();
    if !once.contains(&true) {
        return (args, places);
    }
    let given = args.iter().zip(once).map(|(arg, is_once)| match is_once {
        true => once_in_parts(arg, defs),
        false => arg.clone(),
    });
    (Cow::Owned(given.collect()), places)
}

/// `arg` with a place for its value, or for the values of its parts where the whole is not
/// evaluated at its first use, as in TLC: an interval has places for its bounds, and a function
/// is applied to the points that are used, each evaluated at each use.
fn once_in_parts(arg: &Expr, defs: &Definitions) -> Expr {
    let pair = |build: fn(Box<Expr>, Box<Expr>) -> Expr, l: &Expr, r: &Expr| {
        build(
            Box::new(once_in_parts(l, defs)),
            Box::new(once_in_parts(r, defs)),
        )
    };
    match arg {
        _ if !may_vary(arg, defs) => arg.clone(),
        _ if !is_used_in_parts(arg) => in_new_place(arg),
        Expr::SetRange(l, r) => pair(Expr::SetRange, l, r),
        Expr::Union(l, r) => pair(Expr::Union, l, r),
        Expr::Intersect(l, r) => pair(Expr::Intersect, l, r),
        Expr::SetMinus(l, r) => pair(Expr::SetMinus, l, r),
        Expr::If(condition, then_branch, else_branch) => Expr::If(
            Box::new(once_in_parts(condition, defs)),
            Box::new(once_in_parts(then_branch, defs)),
            Box::new(once_in_parts(else_branch, defs)),
        ),
        _ => arg.clone(),
    }
}

/// Whether the value of `arg` can be an interval or a function as written.
fn is_used_in_parts(arg: &Expr) -> bool {
    crate::lazy_value::one_level(|| match arg {
        Expr::SetRange(..) | Expr::FnDef(..) => true,
        Expr::Union(l, r) | Expr::Intersect(l, r) | Expr::SetMinus(l, r) | Expr::If(_, l, r) => {
            is_used_in_parts(l) || is_used_in_parts(r)
        }
        _ => false,
    })
}

fn in_new_place(arg: &Expr) -> Expr {
    let place = VALUES.with(|values| {
        let mut values = values.borrow_mut();
        values.push(None);
        values.len() - 1
    });
    let place = Expr::Lit(Value::Int(place as i64));
    Expr::Let(ONCE.into(), Box::new(place), Box::new(arg.clone()))
}

/// The place that a `LET` of `name` to `binding` gives the value of its body, if it stands for
/// an argument that is evaluated once.
pub(super) fn place_of(name: &Arc<str>, binding: &Expr) -> Option<usize> {
    match binding {
        Expr::Lit(Value::Int(place)) if name.as_ref() == ONCE => usize::try_from(*place).ok(),
        _ => None,
    }
}

/// Whether an earlier use of the argument gave the value in `place`, which counts in `env`.
pub(super) fn is_known(place: usize, env: &Env) -> bool {
    known_in(place, env).is_some()
}

fn known_in(place: usize, env: &Env) -> Option<Value> {
    VALUES.with(|values| {
        let values = values.borrow();
        let kept = values.get(place)?.as_ref()?;
        kept.is_for(env).then(|| kept.value.clone())
    })
}

/// The value in `place`, which is that of `evaluate` the first time.
pub(super) fn value_in<E>(
    place: usize,
    env: &mut Env,
    evaluate: impl FnOnce(&mut Env) -> Result<Value, E>,
) -> Result<Value, E> {
    if let Some(value) = known_in(place, env) {
        return Ok(value);
    }
    let value = evaluate(env)?;
    let kept = Kept {
        value: value.clone(),
        assigned: assigned_in(env),
    };
    VALUES.with(|values| {
        if let Some(place) = values.borrow_mut().get_mut(place) {
            *place = Some(kept);
        }
    });
    Ok(value)
}
