//! The invariants of a run, checked on each state it finds.
//!
//! A step mostly changes a few variables, and most conjuncts of an invariant, such as those of
//! a type invariant, read one or two. A conjunct that reads only variables with the values they
//! have in a state where the invariants hold holds too, so it is not evaluated again.

use std::cell::{OnceCell, RefCell};
use std::sync::Arc;

use crate::ast::{Env, Expr, Spec, State, Value};
use crate::eval::{
    Definitions, EvalContext, EvalError, bind_state, eval_with_context, evaluation_is_observable,
    is_known_same, references_state,
};

/// A conjunct of an invariant and the positions of the variables it reads, once they are asked
/// for.
struct Conjunct<'a> {
    expr: &'a Expr,
    reads: OnceCell<Vec<usize>>,
}

pub(crate) struct Invariants<'a> {
    spec: &'a Spec,
    defs: &'a Definitions,
    context: EvalContext,
    env: RefCell<Env>,
    conjuncts: Vec<Vec<Conjunct<'a>>>,
}

impl<'a> Invariants<'a> {
    /// Those of `spec`, evaluated with the constants `constants`.
    pub(crate) fn new(spec: &'a Spec, constants: &Env, defs: &'a Definitions) -> Self {
        let conjuncts = |invariant| {
            let mut conjuncts = Vec::new();
            match evaluation_is_observable(invariant, defs) {
                true => conjuncts.push(invariant),
                false => split(invariant, &mut conjuncts),
            }
            conjuncts
                .into_iter()
                .map(|expr| Conjunct {
                    expr,
                    reads: OnceCell::new(),
                })
                .collect()
        };
        Self {
            spec,
            defs,
            context: EvalContext {
                state_vars: spec.vars.clone(),
            },
            env: RefCell::new(constants.clone()),
            conjuncts: spec.invariants.iter().map(conjuncts).collect(),
        }
    }

    /// The first invariant a state violates, in declaration order. TLC checks a state's
    /// invariants when the state is generated: a new state once, a state outside the
    /// `CONSTRAINT` every time, and reports only the first one it violates. `held` is a state
    /// in which all of them hold, if one is known.
    pub(crate) fn first_violated(
        &self,
        state: &State,
        held: Option<&State>,
    ) -> Result<Option<usize>, EvalError> {
        if self.conjuncts.is_empty() {
            return Ok(None);
        }
        let unchanged: Vec<bool> = held.map_or_else(Vec::new, |held| {
            let values = state.values.iter().zip(&held.values);
            values.map(|(new, old)| is_known_same(new, old)).collect()
        });
        let mut env = self.env.borrow_mut();
        bind_state(&mut env, &self.spec.vars, state);
        for (index, (invariant, conjuncts)) in
            self.spec.invariants.iter().zip(&self.conjuncts).enumerate()
        {
            let hold = conjuncts.iter().all(|conjunct| {
                !unchanged.is_empty() && self.reads_only(conjunct, &unchanged)
                    || conjuncts.len() > 1
                        && matches!(
                            self.evaluate(conjunct.expr, &mut env),
                            Ok(Value::Bool(true))
                        )
            });
            if hold {
                continue;
            }
            match self.evaluate(invariant, &mut env)? {
                Value::Bool(true) => {}
                Value::Bool(false) => return Ok(Some(index)),
                other => {
                    return Err(EvalError::type_mismatch_ctx(
                        "Bool",
                        other,
                        "invariant evaluation",
                    ));
                }
            }
        }
        Ok(None)
    }

    fn evaluate(&self, expr: &Expr, env: &mut Env) -> Result<Value, EvalError> {
        eval_with_context(expr, env, self.defs, &self.context)
    }

    /// Whether `conjunct` reads no variable but those that are `unchanged`.
    fn reads_only(&self, conjunct: &Conjunct<'_>, unchanged: &[bool]) -> bool {
        let reads = conjunct.reads.get_or_init(|| {
            let vars: &[Arc<str>] = &self.spec.vars;
            (0..vars.len())
                .filter(|&place| {
                    evaluation_is_observable(conjunct.expr, self.defs)
                        || references_state(conjunct.expr, &vars[place..=place], self.defs)
                })
                .collect()
        });
        reads.iter().all(|&place| unchanged[place])
    }
}

/// Adds the conjuncts of `invariant` to `conjuncts`, in order.
fn split<'a>(invariant: &'a Expr, conjuncts: &mut Vec<&'a Expr>) {
    match invariant {
        Expr::And(left, right) => {
            split(left, conjuncts);
            split(right, conjuncts);
        }
        _ => conjuncts.push(invariant),
    }
}
