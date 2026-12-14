use std::sync::Arc;

use super::core::eval;
use super::error::{EvalError, Result};
use super::global_state::{EvalContext, with_state_vars};
use super::{Definitions, ResolvedInstances};
use crate::ast::{Env, Expr, Value};

pub fn eval_with_instances(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
    instances: &ResolvedInstances,
) -> Result<Value> {
    match expr {
        Expr::QualifiedCall(instance_expr, op, args) => {
            let instance_name = match instance_expr.as_ref() {
                Expr::Var(instance_name) => instance_name,
                Expr::Unparsed(unparsed) => {
                    return Err(EvalError::unparsed(unparsed));
                }
                _ => {
                    return Err(EvalError::domain_error(
                        "eval_with_instances only supports static instance names",
                    ));
                }
            };
            let instance_defs = instances
                .get(instance_name)
                .ok_or_else(|| EvalError::missing_instance(instance_name, defs, "instance"))?;

            let (params, body) = instance_defs.get(op).ok_or_else(|| {
                EvalError::domain_error(format!(
                    "operator {op} not found in instance {}",
                    crate::ast::instance_display(instance_name)
                ))
            })?;

            if args.len() != params.len() {
                return Err(EvalError::domain_error(format!(
                    "{}!{} expects {} args, got {}",
                    crate::ast::instance_display(instance_name),
                    op,
                    params.len(),
                    args.len()
                )));
            }

            let merged_defs = super::with_instance_definitions(defs, instance_name, instance_defs);
            if super::ast_utils::operator_primes_parameter(params, body, &merged_defs) {
                let subs: Vec<(Arc<str>, Expr)> =
                    params.iter().cloned().zip(args.iter().cloned()).collect();
                let applied = crate::substitution::substitute_expr(body, &subs);
                return eval_with_instances(&applied, env, &merged_defs, instances);
            }

            let mut arg_vals = Vec::with_capacity(args.len());
            for arg_expr in args {
                arg_vals.push(eval_with_instances(arg_expr, env, defs, instances)?);
            }
            let mut prevs = Vec::with_capacity(params.len());
            for (param, val) in params.iter().zip(arg_vals) {
                prevs.push((param.clone(), env.insert(param.clone(), val)));
            }
            let result = eval_with_instances(body, env, &merged_defs, instances);
            for (param, prev) in prevs {
                match prev {
                    Some(old) => {
                        env.insert(param, old);
                    }
                    None => {
                        env.remove(&param);
                    }
                }
            }
            result
        }
        _ => eval(expr, env, defs),
    }
}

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
