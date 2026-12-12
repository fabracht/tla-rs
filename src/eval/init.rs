use std::collections::BTreeSet;
use std::sync::Arc;
#[cfg(feature = "profiling")]
use std::time::Instant;

use super::Definitions;
use super::bounded_integers::note_enumeration;
use super::candidates::restore_env;
use super::core::eval;
use super::error::{EvalError, Result};
#[cfg(feature = "profiling")]
use super::global_state::PROFILING_STATS;
use super::helpers::eval_bool;
use crate::ast::{Env, Expr, State, Value};

pub fn init_states(
    init: &Expr,
    vars: &[Arc<str>],
    domains: &Env,
    defs: &Definitions,
) -> Result<Vec<State>> {
    #[cfg(feature = "profiling")]
    let _start = Instant::now();

    let mut initial_env = domains.clone();
    if super::walk::walk_enabled() {
        return super::walk::walk_init(init, &mut initial_env, vars, defs);
    }
    let mut results = Vec::new();
    enumerate_init(init, &mut initial_env, vars, 0, domains, defs, &mut results)?;

    #[cfg(feature = "profiling")]
    PROFILING_STATS.with(|s| {
        let mut stats = s.borrow_mut();
        stats.init_states_time_ns += _start.elapsed().as_nanos();
        stats.init_states_calls += 1;
    });

    Ok(results)
}

fn enumerate_init(
    init: &Expr,
    env: &mut Env,
    vars: &[Arc<str>],
    var_idx: usize,
    domains: &Env,
    defs: &Definitions,
    results: &mut Vec<State>,
) -> Result<()> {
    if var_idx >= vars.len() {
        if eval_bool(init, env, defs)? {
            let values: Vec<Value> = vars
                .iter()
                .filter_map(|var| env.get(var).cloned())
                .collect();
            results.push(State { values });
        }
        return Ok(());
    }

    let var = &vars[var_idx];

    let candidates = match domains.get(var) {
        Some(Value::Set(s)) => s.iter().cloned().collect::<Vec<_>>(),
        _ => infer_init_candidates(init, env, var, defs)?,
    };

    let var = var.clone();
    for candidate in candidates {
        env.insert(var.clone(), candidate);
        enumerate_init(init, env, vars, var_idx + 1, domains, defs, results)?;
    }
    env.remove(&var);

    Ok(())
}

/// How many operator calls the candidate collection for one variable follows
/// with evaluated arguments before it stops with an error rather than return
/// candidates that may be incomplete.
const MAX_INIT_CALLS: usize = 4096;

fn infer_init_candidates(
    init: &Expr,
    env: &mut Env,
    var: &Arc<str>,
    defs: &Definitions,
) -> Result<Vec<Value>> {
    let mut collector = Collector {
        var,
        candidates: BTreeSet::new(),
        not_enumerable: None,
        expanding: Vec::new(),
        calls: 0,
    };
    collector.collect(init, env, defs)?;
    if collector.candidates.is_empty()
        && let Some(source) = collector.not_enumerable
    {
        return Err(EvalError::not_enumerable(var.clone(), source));
    }
    Ok(collector.candidates.into_iter().collect())
}

/// The values `var` is compared with or drawn from in an `Init`, gathered with
/// the variables before it assigned.
struct Collector<'v> {
    var: &'v Arc<str>,
    candidates: BTreeSet<Value>,
    not_enumerable: Option<String>,
    expanding: Vec<Arc<str>>,
    calls: usize,
}

/// An operator body entered with its parameters bound to the evaluated
/// arguments, or with the arguments substituted when one of them does not
/// evaluate, so a parameter never reads a binding of the caller.
enum CallBody {
    Bound(Vec<(Arc<str>, Option<Value>)>),
    Substituted(Expr),
}

fn enter_call(
    params: &[Arc<str>],
    args: &[Expr],
    body: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> CallBody {
    match args
        .iter()
        .map(|arg| eval(arg, env, defs))
        .collect::<Result<Vec<_>>>()
    {
        Ok(values) => CallBody::Bound(
            params
                .iter()
                .zip(values)
                .map(|(param, value)| (param.clone(), env.insert(param.clone(), value)))
                .collect(),
        ),
        Err(_) => {
            let bindings: Vec<(Arc<str>, Expr)> =
                params.iter().cloned().zip(args.iter().cloned()).collect();
            CallBody::Substituted(crate::substitution::substitute_expr(body, &bindings))
        }
    }
}

impl Collector<'_> {
    fn collect(&mut self, expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<()> {
        stacker::maybe_grow(super::STACK_RED_ZONE, super::STACK_GROWTH, || {
            self.collect_node(expr, env, defs)
        })
    }

    fn collect_node(&mut self, expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<()> {
        let var = self.var;
        match expr {
            Expr::Eq(l, r) => {
                if let Expr::Var(name) = l.as_ref()
                    && name == var
                    && let Ok(val) = eval(r, env, defs)
                {
                    self.candidates.insert(val);
                }
                if let Expr::Var(name) = r.as_ref()
                    && name == var
                    && let Ok(val) = eval(l, env, defs)
                {
                    self.candidates.insert(val);
                }
            }
            Expr::In(elem, set) => {
                if let Expr::Var(name) = elem.as_ref()
                    && name == var
                {
                    match eval(set, env, defs) {
                        Ok(Value::Set(s)) => {
                            note_enumeration(&s);
                            for val in s.iter() {
                                self.candidates.insert(val.clone());
                            }
                        }
                        Ok(other) => {
                            self.not_enumerable.get_or_insert(format!(
                                "{} \\in <set>: expected Set, got {}",
                                name,
                                super::error::value_type_name(&other)
                            ));
                        }
                        Err(e) => {
                            self.not_enumerable.get_or_insert(format!(
                                "{} \\in <set>: {}",
                                name,
                                e.short_description()
                            ));
                        }
                    }
                }
            }
            Expr::And(l, r) | Expr::Or(l, r) => {
                self.collect(l, env, defs)?;
                self.collect(r, env, defs)?;
            }
            Expr::LabeledAction(_, labeled) => self.collect(labeled, env, defs)?,
            Expr::QualifiedCall(instance_expr, op, args) => {
                use super::global_state::{PARAMETERIZED_INSTANCES, RESOLVED_INSTANCES};

                let instance_call = match instance_expr.as_ref() {
                    Expr::Var(instance_name) => RESOLVED_INSTANCES.with(|inst_ref| {
                        let instances = inst_ref.borrow();
                        let instance_defs = instances.get(instance_name)?;
                        let (params, body) = instance_defs.get(op)?;
                        (params.len() == args.len()).then(|| {
                            (
                                params.clone(),
                                body.clone(),
                                super::with_instance_definitions(
                                    defs,
                                    instance_name,
                                    instance_defs,
                                ),
                            )
                        })
                    }),
                    Expr::FnCall(instance_name, instance_args) => {
                        PARAMETERIZED_INSTANCES.with(|inst_ref| {
                            let instances = inst_ref.borrow();
                            let param_inst = instances.get(instance_name)?;
                            if instance_args.len() != param_inst.params.len() {
                                return None;
                            }
                            let instance_defs = super::resolve_parameterized_defs_symbolic(
                                param_inst,
                                instance_args.to_vec(),
                            );
                            let scoped = crate::ast::instance_key(instance_name, op);
                            let (params, body) = instance_defs.get(&scoped)?;
                            (params.len() == args.len()).then(|| {
                                (
                                    params.clone(),
                                    body.clone(),
                                    super::with_instance_definitions(
                                        defs,
                                        instance_name,
                                        &instance_defs,
                                    ),
                                )
                            })
                        })
                    }
                    _ => None,
                };
                if let Some((params, body, merged_defs)) = instance_call {
                    match enter_call(&params, args, &body, env, defs) {
                        CallBody::Bound(saved) => {
                            let collected = self.collect(&body, env, &merged_defs);
                            restore_env(env, saved);
                            collected?;
                        }
                        CallBody::Substituted(applied) => {
                            self.collect(&applied, env, &merged_defs)?;
                        }
                    }
                }
            }
            Expr::Exists(bound, domain, body) => {
                if super::ast_utils::references_state(body, std::slice::from_ref(var), defs)
                    && let Ok(Value::Set(domain)) = eval(domain, env, defs)
                {
                    let prev = env.get(bound).cloned();
                    let mut collected = Ok(());
                    for val in domain.iter() {
                        env.insert(bound.clone(), val.clone());
                        collected = self.collect(body, env, defs);
                        if collected.is_err() {
                            break;
                        }
                    }
                    match prev {
                        Some(v) => env.insert(bound.clone(), v),
                        None => env.remove(bound),
                    };
                    collected?;
                }
            }
            Expr::If(condition, then_branch, else_branch) => {
                let condition = eval_bool(condition, env, defs);
                if !matches!(condition, Ok(false)) {
                    self.collect(then_branch, env, defs)?;
                }
                if !matches!(condition, Ok(true)) {
                    self.collect(else_branch, env, defs)?;
                }
            }
            Expr::Case(branches) => {
                for (guard, result) in branches {
                    if !matches!(eval_bool(guard, env, defs), Ok(false)) {
                        self.collect(result, env, defs)?;
                    }
                }
            }
            Expr::Let(bound, binding, body) => {
                if let Some((params, op_body)) = super::ast_utils::let_definition(binding) {
                    let mut local_defs = defs.clone();
                    local_defs.insert(bound.clone(), (params, Arc::new(op_body.clone())));
                    self.collect(body, env, &local_defs)?;
                } else if let Ok(val) = eval(binding, env, defs) {
                    let prev = env.insert(bound.clone(), val);
                    let collected = self.collect(body, env, defs);
                    match prev {
                        Some(v) => env.insert(bound.clone(), v),
                        None => env.remove(bound),
                    };
                    collected?;
                } else {
                    let applied = crate::substitution::substitute_expr(
                        body,
                        &[(bound.clone(), (**binding).clone())],
                    );
                    self.collect(&applied, env, defs)?;
                }
            }
            Expr::Var(name) => {
                if let Some((params, body)) = defs.get(name)
                    && params.is_empty()
                    && !self.expanding.contains(name)
                {
                    let body = body.clone();
                    self.expanding.push(name.clone());
                    let collected = self.collect(&body, env, defs);
                    self.expanding.pop();
                    collected?;
                }
            }
            Expr::FnCall(name, args) => {
                if let Some((params, body)) = defs.get(name)
                    && params.len() == args.len()
                    && super::ast_utils::references_state(expr, std::slice::from_ref(var), defs)
                {
                    let params = params.clone();
                    let body = body.clone();
                    let recursive = self.expanding.contains(name);
                    let entered = enter_call(&params, args, &body, env, defs);
                    let collected = match entered {
                        CallBody::Bound(saved) if self.calls < MAX_INIT_CALLS => {
                            self.calls += 1;
                            self.expanding.push(name.clone());
                            let collected = self.collect(&body, env, defs);
                            self.expanding.pop();
                            restore_env(env, saved);
                            collected
                        }
                        CallBody::Bound(saved) => {
                            restore_env(env, saved);
                            Err(EvalError::domain_error(format!(
                                "cannot collect the initial values of {var}: `{name}` was called more than {MAX_INIT_CALLS} times"
                            )))
                        }
                        CallBody::Substituted(_) if recursive => {
                            Err(EvalError::domain_error(format!(
                                "cannot collect the initial values of {var}: recursive `{name}` is called with arguments that depend on variables not yet assigned"
                            )))
                        }
                        CallBody::Substituted(applied) => {
                            self.expanding.push(name.clone());
                            let collected = self.collect(&applied, env, defs);
                            self.expanding.pop();
                            collected
                        }
                    };
                    collected?;
                }
            }
            _ => {}
        }
        Ok(())
    }
}
