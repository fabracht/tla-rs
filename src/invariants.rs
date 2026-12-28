//! The invariants of a run, checked on each state it finds.
//!
//! Most conjuncts of an invariant, such as those of a type invariant, read one or two
//! variables, which have few different values in many states. The values with which a conjunct
//! was TRUE are remembered, so that it is not evaluated again with them.

use std::cell::{OnceCell, RefCell};
use std::sync::Arc;

use crate::ast::{Env, Expr, Spec, State, Value};
use crate::eval::{
    Definitions, EvalContext, EvalError, bind_state, eval_with_context, evaluation_is_observable,
    references_state,
};
use crate::shared_values::{SeenValues, hash_of};

/// How many combinations of values are remembered for one conjunct.
const REMEMBERED: usize = 1 << 16;

/// How many times a conjunct is looked up before it has to be found half of the times.
const TRIED: usize = 1 << 10;

struct Conjunct<'a> {
    expr: &'a Expr,
    /// The positions of the variables it reads, `None` when its value depends on more or its
    /// evaluation can be observed.
    reads: Option<Vec<usize>>,
    held: RefCell<Held>,
}

/// The values of the variables a conjunct reads with which it was TRUE.
#[derive(Default)]
struct Held {
    values: SeenValues,
    asked: usize,
    found: usize,
}

impl Held {
    fn is_worth_asking(&self) -> bool {
        self.asked < TRIED || self.found * 2 >= self.asked
    }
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
        Self {
            spec,
            defs,
            context: EvalContext {
                state_vars: spec.vars.clone(),
            },
            env: RefCell::new(constants.clone()),
            conjuncts: (spec.invariants.iter())
                .map(|invariant| conjuncts_of(invariant, &spec.vars, defs))
                .collect(),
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
        let hashes: Vec<OnceCell<u64>> = vec![OnceCell::new(); state.values.len()];
        for (index, (invariant, conjuncts)) in
            self.spec.invariants.iter().zip(&self.conjuncts).enumerate()
        {
            let hold = conjuncts
                .iter()
                .all(|conjunct| self.holds(conjunct, state, &hashes, &mut env));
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

    /// Whether `conjunct` is TRUE in `state`, each of whose values has its hash in `hashes` once
    /// it is asked for. One whose evaluation can be observed is not evaluated here.
    fn holds(
        &self,
        conjunct: &Conjunct<'_>,
        state: &State,
        hashes: &[OnceCell<u64>],
        env: &mut Env,
    ) -> bool {
        let Some(reads) = &conjunct.reads else {
            return false;
        };
        let mut held = conjunct.held.borrow_mut();
        let is_true =
            |env: &mut Env| matches!(self.evaluate(conjunct.expr, env), Ok(Value::Bool(true)));
        if !held.is_worth_asking() {
            held.values = SeenValues::default();
            return is_true(env);
        }
        let hash = reads.iter().fold(0, |hash: u64, &place| {
            let value = hashes[place].get_or_init(|| hash_of(&state.values[place]));
            hash.rotate_left(5) ^ value
        });
        let values = || reads.iter().map(|&place| &state.values[place]);
        held.asked += 1;
        if held.values.contains(hash, values()) {
            held.found += 1;
            return true;
        }
        let is_true = is_true(env);
        if is_true && held.values.len() < REMEMBERED {
            held.values.insert(hash, values().cloned().collect());
        }
        is_true
    }
}

/// The conjuncts of `invariant`, in order.
fn conjuncts_of<'a>(
    invariant: &'a Expr,
    vars: &[Arc<str>],
    defs: &Definitions,
) -> Vec<Conjunct<'a>> {
    let mut conjuncts = Vec::new();
    let is_observable = evaluation_is_observable(invariant, defs);
    match is_observable {
        true => conjuncts.push(invariant),
        false => split(invariant, &mut conjuncts),
    }
    let reads = |expr| {
        (0..vars.len())
            .filter(|&place| references_state(expr, &vars[place..=place], defs))
            .collect()
    };
    conjuncts
        .into_iter()
        .map(|expr| Conjunct {
            expr,
            reads: (!is_observable).then(|| reads(expr)),
            held: RefCell::default(),
        })
        .collect()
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
