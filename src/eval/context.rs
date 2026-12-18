use super::Definitions;
use super::core::eval;
use super::error::Result;
use super::global_state::{EvalContext, with_state_vars};
use crate::ast::{Env, Expr, Value};

/// `expr` where `ENABLED` may appear: it reads the current values of
/// `ctx.state_vars` from `env`.
pub fn eval_with_context(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
    ctx: &EvalContext,
) -> Result<Value> {
    with_state_vars(&ctx.state_vars, || eval(expr, env, defs))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::ResolvedInstances;
    use crate::eval::global_state::{clear_resolved_instances, set_resolved_instances};
    use std::sync::Arc;

    fn name(text: &str) -> Arc<str> {
        Arc::from(text)
    }

    fn apply(operator: &str, arg: Expr) -> Expr {
        Expr::FnCall(name(operator), vec![arg])
    }

    fn inc(offset: i64) -> (Vec<Arc<str>>, Arc<Expr>) {
        (
            vec![name("a")],
            Arc::new(Expr::Add(
                Box::new(Expr::Var(name("a"))),
                Box::new(Expr::Lit(Value::Int(offset))),
            )),
        )
    }

    /// The instance `I` as resolution leaves it: each definition under its name
    /// and under `I.name`, with the references between them renamed to `I.name`.
    fn instance() -> Definitions {
        let twice = (
            vec![name("F"), name("a")],
            Arc::new(apply("F", apply("F", Expr::Var(name("a"))))),
        );
        let both = (
            vec![name("F"), name("a")],
            Arc::new(apply("F", apply("I.Inc", Expr::Var(name("a"))))),
        );
        Definitions::from([
            (name("Inc"), inc(1)),
            (name("I.Inc"), inc(1)),
            (name("Twice"), twice.clone()),
            (name("I.Twice"), twice),
            (name("Both"), both.clone()),
            (name("I.Both"), both),
        ])
    }

    fn call_with_callers_inc(op: &str) -> Result<Value> {
        set_resolved_instances(ResolvedInstances::from([(name("I"), instance())]));
        let defs = Definitions::from([(name("Inc"), inc(100))]);
        let call = Expr::QualifiedCall(
            Box::new(Expr::Var(name("I"))),
            name(op),
            vec![Expr::Var(name("Inc")), Expr::Lit(Value::Int(0))],
        );
        let value = eval(&call, &mut Env::new(), &defs);
        clear_resolved_instances();
        value
    }

    #[test]
    fn an_operator_argument_names_the_callers_operator() {
        let twice = call_with_callers_inc("Twice");
        assert!(matches!(twice, Ok(Value::Int(200))), "{twice:?}");
        let both = call_with_callers_inc("Both");
        assert!(matches!(both, Ok(Value::Int(101))), "{both:?}");
    }
}
