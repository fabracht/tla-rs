//! The invariants of a run, checked on each state it finds.

use std::cell::RefCell;

use crate::ast::{Env, Spec, State, Value};
use crate::conditions::{Condition, Conditions};
use crate::eval::{Definitions, EvalContext, EvalError, bind_state, eval_with_context};

pub(crate) struct Invariants<'a> {
    spec: &'a Spec,
    defs: &'a Definitions,
    context: EvalContext,
    env: RefCell<Env>,
    conditions: Conditions<'a>,
    parts: Vec<Option<Condition>>,
}

/// The invariants a state violates, of those checked, in declaration order, and the error that
/// ended the check.
#[derive(Default)]
pub(crate) struct Verdict {
    pub(crate) violated: Vec<usize>,
    pub(crate) error: Option<EvalError>,
}

impl<'a> Invariants<'a> {
    /// Those of `spec`, evaluated with the constants `constants`.
    pub(crate) fn new(spec: &'a Spec, constants: &Env, defs: &'a Definitions) -> Self {
        let conditions = Conditions::new(&spec.vars, defs);
        Self {
            spec,
            defs,
            context: EvalContext {
                state_vars: spec.vars.clone(),
            },
            env: RefCell::new(constants.clone()),
            parts: (spec.invariants.iter())
                .map(|invariant| conditions.condition(invariant))
                .collect(),
            conditions,
        }
    }

    /// The verdict on a state. TLC checks a state's invariants when the state is generated: a
    /// new state once, a state outside the `CONSTRAINT` every time. It stops at the first one
    /// violated, but on an initial state it goes on when the search continues after a
    /// violation, which is `checks_all`.
    pub(crate) fn verdict(&self, state: &State, checks_all: bool) -> Verdict {
        let mut verdict = Verdict::default();
        if self.spec.invariants.is_empty() {
            return verdict;
        }
        let mut env = self.env.borrow_mut();
        bind_state(&mut env, &self.spec.vars, state);
        for (index, (invariant, condition)) in
            self.spec.invariants.iter().zip(&self.parts).enumerate()
        {
            let value = condition
                .as_ref()
                .and_then(|condition| self.conditions.value(condition, &mut env));
            if value == Some(Value::Bool(true)) {
                continue;
            }
            let error = match eval_with_context(invariant, &mut env, self.defs, &self.context) {
                Ok(Value::Bool(true)) => continue,
                Ok(Value::Bool(false)) => {
                    verdict.violated.push(index);
                    if checks_all {
                        continue;
                    }
                    return verdict;
                }
                Ok(other) => EvalError::type_mismatch_ctx("Bool", other, "invariant evaluation"),
                Err(error) => error,
            };
            verdict.error = Some(error);
            return verdict;
        }
        verdict
    }
}
