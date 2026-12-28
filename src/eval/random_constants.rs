//! The value of an [`Expr::RandomConstant`]. TLC evaluates such a definition once, before the
//! search. Here its choices are drawn from numbers that depend on the seed of the run, on the
//! definition and on the instance it is in, so that every evaluation of it, in any order, gives
//! the same value, and one that nothing needs is not evaluated.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::Arc;

use super::error::Result;
use super::global_state::{effects_silenced, with_state_vars_in_scope};
use super::{Definitions, Env, eval, reads_variables, uses_search_data};
use crate::ast::{Expr, Value};

/// A definition, by its name and the instance it is in, and its body there.
type Evaluated = ((Arc<str>, Expr), Expr);

thread_local! {
    static SEED: Cell<u64> = const { Cell::new(0) };
    static CHOICES: RefCell<Option<fastrand::Rng>> = const { RefCell::new(None) };
    static VALUES: RefCell<HashMap<Evaluated, Value>> = RefCell::new(HashMap::new());
}

pub(super) fn set_seed(seed: u64) {
    SEED.with(|cell| cell.set(seed));
    forget();
}

/// Drops the values kept for the last run.
pub(super) fn forget() {
    VALUES.with_borrow_mut(HashMap::clear);
}

/// The number below `count` that a `RandomElement` takes inside a random constant, or `None`
/// outside of one.
pub(super) fn choice(count: usize) -> Option<usize> {
    CHOICES.with_borrow_mut(|choices| choices.as_mut().map(|numbers| numbers.usize(..count)))
}

struct RestoreChoices(Option<fastrand::Rng>);

impl Drop for RestoreChoices {
    fn drop(&mut self) {
        let outside = self.0.take();
        CHOICES.with_borrow_mut(|choices| *choices = outside);
    }
}

/// The value of the definition `name` in `instance`, whose body is `body`. In an instance that
/// puts an expression of the state for a constant, the value belongs to the state, and is not
/// kept. Where the cfg replaces a constant that it reads by a definition that changes in the
/// search, it is no constant, and the choice is made at each use.
#[inline(never)]
pub(super) fn value(
    (name, instance): (&Arc<str>, &Expr),
    body: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let evaluated = ((name.clone(), instance.clone()), body.clone());
    if let Some(value) = VALUES.with_borrow(|values| values.get(&evaluated).cloned()) {
        return Ok(value);
    }
    if uses_search_data(body, defs) {
        return eval(body, env, defs);
    }
    let state: Option<Vec<Option<Value>>> = with_state_vars_in_scope(|vars| {
        vars.filter(|vars| reads_variables(body, vars, defs))
            .map(|vars| vars.iter().map(|var| env.get(var).cloned()).collect())
    });
    let mut hasher = DefaultHasher::new();
    (SEED.with(Cell::get), name, instance, &state).hash(&mut hasher);
    let numbers = fastrand::Rng::with_seed(hasher.finish());
    let outside = RestoreChoices(CHOICES.replace(Some(numbers)));
    let value = eval(body, env, defs);
    drop(outside);
    if let Ok(value) = &value
        && state.is_none()
        && !effects_silenced()
    {
        VALUES.with_borrow_mut(|values| values.insert(evaluated, value.clone()));
    }
    value
}
