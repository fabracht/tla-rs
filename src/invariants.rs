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

    /// The first invariant a state violates, in declaration order. TLC checks a state's
    /// invariants when the state is generated: a new state once, a state outside the
    /// `CONSTRAINT` every time, and reports only the first one it violates.
    pub(crate) fn first_violated(&self, state: &State) -> Result<Option<usize>, EvalError> {
        if self.spec.invariants.is_empty() {
            return Ok(None);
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
            match eval_with_context(invariant, &mut env, self.defs, &self.context)? {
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
}
