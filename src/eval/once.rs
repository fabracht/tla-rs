//! Arguments of a call that are evaluated once, at their first use, as in TLC: the walker writes
//! an argument out for its parameter, so one that makes a random choice or runs a side effect
//! would do so at each use. An argument that is a step of the action, such as `p` in
//! `Op(p) == p /\ x' = 1`, is walked as the action it is, unless an earlier use gave its value.

use super::ast_utils::{holds_prime, is_operator_reference, reaches_primed};
use super::search_reads::varies_within_step;
use super::{Definitions, Env};
use crate::ast::{Expr, Value};
use std::borrow::Cow;
use std::cell::RefCell;
use std::sync::Arc;

/// The name of the `LET` that stands for such an argument: it binds the place of its value.
const ONCE: &str = "$once";

thread_local! {
    static VALUES: RefCell<Vec<Option<Value>>> = const { RefCell::new(Vec::new()) };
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
/// is an operator, primes a variable or belongs to a parameter that `body` primes. The arguments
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
            && !holds_prime(arg, defs)
            && !reaches_primed(body, std::slice::from_ref(param), body_defs)
    };
    let once: Vec<bool> = params.iter().zip(args.iter()).map(is_once).collect();
    if !once.contains(&true) {
        return (args, places);
    }
    let given = args.iter().zip(once).map(|(arg, is_once)| match is_once {
        true => in_new_place(arg),
        false => arg.clone(),
    });
    (Cow::Owned(given.collect()), places)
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

/// Whether an earlier use of the argument gave the value in `place`.
pub(super) fn is_known(place: usize) -> bool {
    VALUES.with(|values| matches!(values.borrow().get(place), Some(Some(_))))
}

/// The value in `place`, which is that of `evaluate` the first time.
pub(super) fn value_in<E>(
    place: usize,
    evaluate: impl FnOnce() -> Result<Value, E>,
) -> Result<Value, E> {
    let known = VALUES.with(|values| values.borrow().get(place).cloned().flatten());
    if let Some(value) = known {
        return Ok(value);
    }
    let value = evaluate()?;
    VALUES.with(|values| {
        if let Some(kept) = values.borrow_mut().get_mut(place) {
            *kept = Some(value.clone());
        }
    });
    Ok(value)
}
