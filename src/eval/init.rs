use std::collections::BTreeSet;
use std::sync::Arc;
#[cfg(feature = "profiling")]
use std::time::Instant;

use super::Definitions;
use super::ast_utils::infix_call;
use super::candidates::restore_env;
use super::compare::{OnMismatch, with_on_mismatch};
use super::core::eval;
use super::enumerate::Generated;
use super::error::{EvalError, Result};
#[cfg(feature = "profiling")]
use super::global_state::PROFILING_STATS;
use super::global_state::{forget_walked_for_effects, without_effects};
use super::helpers::{elements_within_bound, eval_bool, eval_set_within_bound};
use super::infinite_sets::is_infinite;
use super::walk::StopAt;
use crate::ast::{Env, Expr, State, Value};

pub struct InitialStates {
    pub states: Vec<State>,
    /// For each of `states`, how many `Init` had generated before it, equal ones
    /// included.
    pub first_generated_at: Vec<usize>,
    pub generated: usize,
}

pub fn init_states(
    init: &Expr,
    vars: &[Arc<str>],
    domains: &Env,
    defs: &Definitions,
) -> Result<Vec<State>> {
    generate_initial_states(init, vars, domains, defs).map(|initial| initial.states)
}

pub fn generate_initial_states(
    init: &Expr,
    vars: &[Arc<str>],
    domains: &Env,
    defs: &Definitions,
) -> Result<InitialStates> {
    observed_initial_states(init, vars, domains, defs, None).into_result()
}

/// The initial states in the order TLC generates them, asking `observe` about each as it
/// is produced, which the walker then does in either engine. The inference engine looks for
/// the values of a variable in all of `Init` before it produces a state, so an `Init` with
/// an error is left to the walker, which gives the states before it.
pub(crate) fn observed_initial_states(
    init: &Expr,
    vars: &[Arc<str>],
    domains: &Env,
    defs: &Definitions,
    observe: Option<&StopAt<'_>>,
) -> Generated<InitialStates> {
    #[cfg(feature = "profiling")]
    let _start = Instant::now();

    let mut initial_env = domains.clone();
    forget_walked_for_effects();
    if super::walk::walk_enabled() || observe.is_some() {
        return super::walk::walk_init(init, &mut initial_env, vars, defs, observe);
    }
    let mut results = Vec::new();
    let (enumerated, seen) = without_effects(|| {
        enumerate_init(init, &mut initial_env, vars, 0, domains, defs, &mut results)
    });
    if super::ast_utils::needs_effects_in_order(init, defs, seen) || enumerated.is_err() {
        return super::walk::walk_init(init, &mut domains.clone(), vars, defs, None);
    }

    #[cfg(feature = "profiling")]
    PROFILING_STATS.with(|s| {
        let mut stats = s.borrow_mut();
        stats.init_states_time_ns += _start.elapsed().as_nanos();
        stats.init_states_calls += 1;
    });

    Generated {
        found: InitialStates {
            generated: results.len(),
            first_generated_at: (0..results.len()).collect(),
            states: results,
        },
        error: None,
    }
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
        if with_on_mismatch(OnMismatch::False, || eval_bool(init, env, defs))? {
            let values: Vec<Value> = vars
                .iter()
                .filter_map(|var| env.get(var).cloned())
                .collect();
            results.push(super::infinite_sets::state_of(vars, values)?);
        }
        return Ok(());
    }

    let var = &vars[var_idx];

    let candidates = match domains.get(var) {
        Some(Value::Set(s)) => s.iter().cloned().collect::<Vec<_>>(),
        _ => infer_init_candidates(init, env, &vars[var_idx..], defs)?,
    };

    let var = var.clone();
    for candidate in candidates {
        env.insert(var.clone(), candidate);
        enumerate_init(init, env, vars, var_idx + 1, domains, defs, results)?;
    }
    env.remove(&var);

    Ok(())
}

/// How deeply one recursive operator that can assign the variable is followed,
/// and how many calls of such operators are followed in all, while collecting
/// the variable's candidates. Past either, the collection stops with an error
/// rather than return candidates that may be incomplete.
const MAX_INIT_RECURSION_DEPTH: usize = 4096;
const MAX_INIT_RECURSIVE_CALLS: usize = 100_000;
/// How deeply one recursive operator is followed with its arguments substituted,
/// which can grow at each call.
const MAX_INIT_SUBSTITUTED_DEPTH: usize = 256;

/// `unassigned` holds the variable whose candidates are collected, then the
/// variables after it, none of which is assigned yet.
fn infer_init_candidates(
    init: &Expr,
    env: &mut Env,
    unassigned: &[Arc<str>],
    defs: &Definitions,
) -> Result<Vec<Value>> {
    let var = &unassigned[0];
    let mut collector = Collector {
        var,
        unassigned,
        candidates: BTreeSet::new(),
        not_enumerable: None,
        pending_error: None,
        expanding: Vec::new(),
        calls: 0,
    };
    collector.collect(init, env, defs, true)?;
    if let Some(error) = collector.pending_error {
        return Err(error);
    }
    if collector.candidates.is_empty()
        && let Some(source) = collector.not_enumerable
    {
        return Err(EvalError::not_enumerable(var.clone(), source));
    }
    Ok(collector.candidates.into_iter().collect())
}

/// The values `var` is compared with or drawn from in an `Init`, gathered with
/// the variables before it assigned.
///
/// A subexpression is *reached* when TLC evaluates it while generating the
/// initial states with the variables assigned so far: every conjunct before it
/// on its path holds, or may hold, and every `IF`/`CASE` guard above it selects its branch.
/// An evaluation error in a reached expression that reads no unassigned
/// variable is the spec's own error and is returned; anywhere else an error
/// only means the expression does not give a candidate. A conjunct is taken to
/// hold for the one after it, whose error is kept in `pending_error`; the
/// conjunct is evaluated only then, to keep the error or drop it. Nothing is
/// collected twice, so the check evaluates nothing more often.
struct Collector<'v> {
    var: &'v Arc<str>,
    unassigned: &'v [Arc<str>],
    candidates: BTreeSet<Value>,
    not_enumerable: Option<String>,
    pending_error: Option<EvalError>,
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
            CallBody::Substituted(crate::substitution::applied(body, &bindings))
        }
    }
}

impl Collector<'_> {
    fn collect(
        &mut self,
        expr: &Expr,
        env: &mut Env,
        defs: &Definitions,
        reached: bool,
    ) -> Result<()> {
        stacker::maybe_grow(super::STACK_RED_ZONE, super::STACK_GROWTH, || {
            self.collect_node(expr, env, defs, reached)
        })
    }

    /// Whether `expr` reads none of the variables not yet assigned, so that its
    /// value, or its error, does not depend on them. `Trace` reads them all, but
    /// fails while one is unassigned as it does in TLC, so it does not count, nor
    /// do the other built-ins whose value depends on the run.
    fn settled(&self, expr: &Expr, defs: &Definitions) -> bool {
        !super::ast_utils::reads_variables(expr, self.unassigned, defs)
    }

    /// The value `var` takes from `var = value_side`: an error is kept pending
    /// when the equation is reached and `value_side` reads no unassigned
    /// variable.
    fn assigned_value(
        &mut self,
        value_side: &Expr,
        env: &mut Env,
        defs: &Definitions,
        reached: bool,
    ) -> Option<Value> {
        match eval(value_side, env, defs) {
            Ok(value) => Some(value),
            Err(error) => {
                if reached && self.settled(value_side, defs) {
                    self.pending_error.get_or_insert(error);
                }
                None
            }
        }
    }

    /// Evaluates the guard of an `IF` or `CASE` branch, once, as without the
    /// check. When the guard is reached and reads no unassigned variable, its
    /// truth decides whether its branches are reached and its error is kept
    /// pending; otherwise its truth is `None`.
    fn guard(
        &mut self,
        guard: &Expr,
        env: &mut Env,
        defs: &Definitions,
        reached: bool,
    ) -> (Result<bool>, Option<bool>) {
        let holds = eval_bool(guard, env, defs);
        if !reached || !self.settled(guard, defs) {
            return (holds, None);
        }
        let truth = match &holds {
            Ok(value) => Some(*value),
            Err(error) => {
                self.pending_error.get_or_insert(error.clone());
                None
            }
        };
        (holds, truth)
    }

    /// Whether TLC may go past the conjunct `guard`: it holds, or it is not known to,
    /// because it reads an unassigned variable or evaluating it once more could be
    /// observed, and the walker then judges the error behind it. Its error is returned.
    fn passes_conjunct(&self, guard: &Expr, env: &mut Env, defs: &Definitions) -> Result<bool> {
        if !self.settled(guard, defs) || super::ast_utils::evaluation_is_observable(guard, defs) {
            return Ok(true);
        }
        eval_bool(guard, env, defs)
    }

    fn collect_node(
        &mut self,
        expr: &Expr,
        env: &mut Env,
        defs: &Definitions,
        reached: bool,
    ) -> Result<()> {
        let var = self.var;
        match expr {
            Expr::Eq(l, r) => {
                if let Expr::Var(name) = l.as_ref()
                    && name == var
                    && let Some(val) = self.assigned_value(r, env, defs, reached)
                {
                    self.candidates.insert(val);
                }
                if let Expr::Var(name) = r.as_ref()
                    && name == var
                    && let Some(val) = self.assigned_value(l, env, defs, reached)
                {
                    self.candidates.insert(val);
                }
            }
            Expr::In(elem, set) => {
                if let Expr::Var(name) = elem.as_ref()
                    && name == var
                {
                    match eval(set, env, defs).and_then(|value| match value {
                        _ if matches!(value, Value::Set(_)) || is_infinite(&value) => {
                            elements_within_bound(&value).map(Ok)
                        }
                        other => Ok(Err(other)),
                    }) {
                        Ok(Ok(elements)) => self.candidates.extend(elements),
                        Ok(Err(other)) => {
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
            Expr::And(l, r) => {
                let outer = self.pending_error.take();
                let left = self.collect(l, env, defs, reached);
                let left_pending = self.pending_error.take();
                let right = self.collect(r, env, defs, reached);
                let kept = match self.pending_error.take() {
                    Some(error) => match self.passes_conjunct(l, env, defs) {
                        Ok(true) => Some(error),
                        Ok(false) => None,
                        Err(guard_error) => Some(guard_error),
                    },
                    None => None,
                };
                self.pending_error = outer.or(left_pending).or(kept);
                if left.is_err() && !fixes_variable(r, var, env, defs) {
                    left?;
                }
                if right.is_err() && !fixes_variable(l, var, env, defs) {
                    right?;
                }
            }
            Expr::Or(l, r) => {
                self.collect(l, env, defs, reached)?;
                self.collect(r, env, defs, reached)?;
            }
            Expr::LabeledAction(_, labeled) => self.collect(labeled, env, defs, reached)?,
            Expr::QualifiedCall(instance_expr, op, args) => {
                use super::global_state::RESOLVED_INSTANCES;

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
                        let instance_defs = super::global_state::parameterized_definitions(
                            instance_name,
                            instance_args.clone(),
                        );
                        instance_defs.and_then(|instance_defs| {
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
                            let collected = self.collect(&body, env, &merged_defs, reached);
                            restore_env(env, saved);
                            collected?;
                        }
                        CallBody::Substituted(applied) => {
                            self.collect(&applied, env, &merged_defs, reached)?;
                        }
                    }
                }
            }
            Expr::Exists(bound, domain, body) => {
                if may_assign(body, var, &[], &[], defs, &mut Vec::new())
                    && let Ok(domain) = eval_set_within_bound(domain, env, defs)
                {
                    let prev = env.get(bound).cloned();
                    let mut collected = Ok(());
                    for val in domain {
                        env.insert(bound.clone(), val);
                        collected = self.collect(body, env, defs, reached);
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
                let (condition, truth) = self.guard(condition, env, defs, reached);
                if !matches!(condition, Ok(false)) {
                    self.collect(then_branch, env, defs, truth == Some(true))?;
                }
                if !matches!(condition, Ok(true)) {
                    self.collect(else_branch, env, defs, truth == Some(false))?;
                }
            }
            Expr::Case(branches) => {
                let mut undecided = reached;
                for (guard, result) in branches {
                    let (holds, truth) = self.guard(guard, env, defs, undecided);
                    undecided = truth == Some(false);
                    if !matches!(holds, Ok(false)) {
                        self.collect(result, env, defs, truth == Some(true))?;
                    }
                }
            }
            Expr::Let(bound, binding, body) => {
                if let Some((params, op_body)) = super::ast_utils::let_definition(binding) {
                    let mut local_defs = defs.clone();
                    local_defs.insert(bound.clone(), (params, Arc::new(op_body.clone())));
                    self.collect(body, env, &local_defs, reached)?;
                } else if let Ok(val) = eval(binding, env, defs) {
                    let prev = env.insert(bound.clone(), val);
                    let collected = self.collect(body, env, defs, reached);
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
                    self.collect(&applied, env, defs, reached)?;
                }
            }
            Expr::Var(name) => {
                if let Some((params, body)) = defs.get(name)
                    && params.is_empty()
                    && !self.expanding.contains(name)
                {
                    let body = body.clone();
                    self.expanding.push(name.clone());
                    let collected = self.collect(&body, env, defs, reached);
                    self.expanding.pop();
                    collected?;
                }
            }
            Expr::CustomOp(name, left, right) => {
                self.collect(&infix_call(name, left, right), env, defs, reached)?;
            }
            Expr::FnCall(name, args) => {
                if let Some((params, body)) = defs.get(name)
                    && params.len() == args.len()
                    && may_assign(expr, var, &[], &[], defs, &mut Vec::new())
                {
                    let params = params.clone();
                    let body = body.clone();
                    let recursive = super::ast_utils::calls_itself(name, &body, defs);
                    let written = crate::ast::written_name(name);
                    let depth = self.expanding.iter().filter(|open| *open == name).count();
                    let entered = enter_call(&params, args, &body, env, defs);
                    let collected = match entered {
                        CallBody::Bound(saved)
                            if recursive
                                && (depth >= MAX_INIT_RECURSION_DEPTH
                                    || self.calls >= MAX_INIT_RECURSIVE_CALLS) =>
                        {
                            restore_env(env, saved);
                            Err(EvalError::domain_error(format!(
                                "cannot collect the initial values of {var}: recursive `{written}` does not settle while variables it reads are not yet assigned"
                            )))
                        }
                        CallBody::Bound(saved) => {
                            if recursive {
                                self.calls += 1;
                            }
                            self.expanding.push(name.clone());
                            let collected = self.collect(&body, env, defs, reached);
                            self.expanding.pop();
                            restore_env(env, saved);
                            collected
                        }
                        CallBody::Substituted(_)
                            if recursive && grows_when_substituted(args, env, defs) =>
                        {
                            Err(EvalError::domain_error(format!(
                                "cannot collect the initial values of {var}: recursive `{written}` is called with an argument that depends on variables not yet assigned and is not a name"
                            )))
                        }
                        CallBody::Substituted(_)
                            if recursive
                                && (depth >= MAX_INIT_SUBSTITUTED_DEPTH
                                    || self.calls >= MAX_INIT_RECURSIVE_CALLS) =>
                        {
                            Err(EvalError::domain_error(format!(
                                "cannot collect the initial values of {var}: recursive `{written}` does not settle while variables it reads are not yet assigned"
                            )))
                        }
                        CallBody::Substituted(applied) => {
                            if recursive {
                                self.calls += 1;
                            }
                            self.expanding.push(name.clone());
                            let collected = self.collect(&applied, env, defs, reached);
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

/// Whether `expr` alone fixes the values `var` can take in an `Init`: an
/// `=` with `var` whose other side evaluates, an `\in` with `var` whose set
/// evaluates to a set, a conjunction with such a conjunct, a disjunction or
/// `\E` whose every case fixes them, or a call of an operator that does. The
/// candidates of the other conjuncts of a conjunction are then not needed.
fn fixes_variable(expr: &Expr, var: &Arc<str>, env: &mut Env, defs: &Definitions) -> bool {
    let is_var = |e: &Expr| matches!(e, Expr::Var(name) if name == var);
    match expr {
        Expr::Eq(l, r) => {
            (is_var(l) && eval(r, env, defs).is_ok()) || (is_var(r) && eval(l, env, defs).is_ok())
        }
        Expr::In(elem, set) => is_var(elem) && eval_set_within_bound(set, env, defs).is_ok(),
        Expr::And(l, r) => fixes_variable(l, var, env, defs) || fixes_variable(r, var, env, defs),
        Expr::Or(l, r) => fixes_variable(l, var, env, defs) && fixes_variable(r, var, env, defs),
        Expr::Exists(bound, domain, body) => {
            let Ok(domain) = eval_set_within_bound(domain, env, defs) else {
                return false;
            };
            let outer = env.get(bound).cloned();
            let fixes = domain.into_iter().all(|value| {
                env.insert(bound.clone(), value);
                fixes_variable(body, var, env, defs)
            });
            restore_env(env, vec![(bound.clone(), outer)]);
            fixes
        }
        Expr::Let(name, binding, body) if super::ast_utils::is_operator_argument(binding, defs) => {
            let passed = [(name.clone(), binding.as_ref().clone())];
            let body = crate::substitution::substitute_expr(body, &passed);
            fixes_variable(&body, var, env, defs)
        }
        Expr::Let(name, binding, body)
            if super::ast_utils::let_definition(binding).is_none() && name != var =>
        {
            let Ok(value) = eval(binding, env, defs) else {
                return false;
            };
            let outer = env.insert(name.clone(), value);
            let fixes = fixes_variable(body, var, env, defs);
            restore_env(env, vec![(name.clone(), outer)]);
            fixes
        }
        Expr::LabeledAction(_, labeled) => fixes_variable(labeled, var, env, defs),
        Expr::CustomOp(name, left, right) => {
            fixes_variable(&infix_call(name, left, right), var, env, defs)
        }
        Expr::FnCall(name, args) => match defs.get(name) {
            Some((params, body))
                if params.len() == args.len()
                    && !super::ast_utils::calls_itself(name, body, defs) =>
            {
                let bindings: Vec<(Arc<str>, Expr)> =
                    params.iter().cloned().zip(args.iter().cloned()).collect();
                let applied = crate::substitution::substitute_expr(body, &bindings);
                fixes_variable(&applied, var, env, defs)
            }
            _ => false,
        },
        _ => false,
    }
}

/// Whether substituting the arguments of a recursive call can make them grow
/// at each call: an argument that does not evaluate yet and is not a name.
fn grows_when_substituted(args: &[Expr], env: &mut Env, defs: &Definitions) -> bool {
    args.iter()
        .any(|arg| !matches!(arg, Expr::Var(_)) && eval(arg, env, defs).is_err())
}

/// An operator being looked through by `may_assign`: its name, its definition
/// (the body's address, so that `LET` operators of one name in different scopes
/// differ) and the names its body reads as the variable.
type Visit = (Arc<str>, usize, Vec<Alias>);

/// A name bound to an expression that mentions the variable, and whether that
/// expression can assign it: `x = 1` can, `x < 1` cannot.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Alias {
    name: Arc<str>,
    assigns: bool,
}

/// Whether collecting `expr` can add a candidate for `var`: an `=` or `\in` with
/// `var`, or a name bound to an expression that mentions it (`aliases`), on a
/// side, in a position the collector reads, directly or through the operators
/// it calls. A `LET` operator (its body's address in `let_ops`) keeps the
/// caller's aliases other than its parameters, since it reads the names around
/// it; any other operator reads only its parameters. A binding, `LET` or
/// parameter, of an alias's name to an expression that does not mention `var`
/// hides it. A name bound to an expression that can assign the variable can be the
/// whole conjunct that does (`a /\ b` with `x = 1` passed for `a`). An operator passed
/// as an argument can when its body can, its own parameters standing for the variable
/// too. An instance call is taken to be able to.
fn may_assign(
    expr: &Expr,
    var: &Arc<str>,
    aliases: &[Alias],
    let_ops: &[usize],
    defs: &Definitions,
    visiting: &mut Vec<Visit>,
) -> bool {
    let is_target = |e: &Expr| matches!(e, Expr::Var(name) if name == var || aliases.iter().any(|alias| alias.name == *name));
    let mentions_target = |e: &Expr| {
        let mut names: Vec<Arc<str>> = aliases.iter().map(|alias| alias.name.clone()).collect();
        names.push(var.clone());
        super::ast_utils::references_state(e, &names, defs)
    };
    let recurse =
        |e: &Expr, visiting: &mut Vec<Visit>| may_assign(e, var, aliases, let_ops, defs, visiting);
    let operator_assigns = |params: &[Arc<str>], body: &Expr, visiting: &mut Vec<Visit>| {
        let names: Vec<Alias> = aliases
            .iter()
            .filter(|alias| !params.contains(&alias.name))
            .cloned()
            .chain(params.iter().map(|param| Alias {
                name: param.clone(),
                assigns: false,
            }))
            .collect();
        may_assign(body, var, &names, let_ops, defs, visiting)
    };
    let can_assign = |e: &Expr, visiting: &mut Vec<Visit>| match e {
        Expr::Lambda(params, body) => operator_assigns(params, body, visiting),
        Expr::QualifiedCall(_, _, args) if args.is_empty() => true,
        _ => super::ast_utils::is_operator_argument(e, defs) || recurse(e, visiting),
    };
    let enter =
        |name: &Arc<str>, body: &Arc<Expr>, names: Vec<Alias>, visiting: &mut Vec<Visit>| {
            let address = Arc::as_ptr(body) as usize;
            let key = (name.clone(), address, names);
            if visiting.contains(&key) {
                return false;
            }
            let names = key.2.clone();
            visiting.push(key);
            let body = body.clone();
            let assigns = may_assign(&body, var, &names, let_ops, defs, visiting);
            visiting.pop();
            assigns
        };
    match expr {
        Expr::Eq(l, r) => is_target(l) || is_target(r),
        Expr::In(elem, _) => is_target(elem),
        Expr::And(l, r) | Expr::Or(l, r) => recurse(l, visiting) || recurse(r, visiting),
        Expr::LabeledAction(_, labeled) => recurse(labeled, visiting),
        Expr::If(_, then_branch, else_branch) => {
            recurse(then_branch, visiting) || recurse(else_branch, visiting)
        }
        Expr::Case(branches) => branches.iter().any(|(_, result)| recurse(result, visiting)),
        Expr::Exists(_, _, body) => recurse(body, visiting),
        Expr::Let(bound, binding, body) => match super::ast_utils::let_definition(binding) {
            Some((params, op_body)) => {
                let op_body = Arc::new(op_body.clone());
                let mut scoped_ops = let_ops.to_vec();
                scoped_ops.push(Arc::as_ptr(&op_body) as usize);
                let mut local_defs = defs.clone();
                local_defs.insert(bound.clone(), (params, op_body));
                may_assign(body, var, aliases, &scoped_ops, &local_defs, visiting)
            }
            None => {
                let mut scoped: Vec<Alias> = aliases
                    .iter()
                    .filter(|alias| alias.name != *bound)
                    .cloned()
                    .collect();
                if mentions_target(binding) {
                    scoped.push(Alias {
                        name: bound.clone(),
                        assigns: can_assign(binding, visiting),
                    });
                }
                may_assign(body, var, &scoped, let_ops, defs, visiting)
            }
        },
        Expr::Var(name) | Expr::FnCall(name, _)
            if aliases
                .iter()
                .any(|alias| alias.assigns && alias.name == *name) =>
        {
            true
        }
        Expr::Var(name) => match defs.get(name) {
            Some((params, body)) if params.is_empty() => {
                let inherited = if let_ops.contains(&(Arc::as_ptr(body) as usize)) {
                    aliases.to_vec()
                } else {
                    Vec::new()
                };
                enter(name, body, inherited, visiting)
            }
            _ => false,
        },
        Expr::FnCall(name, args) => match defs.get(name) {
            Some((params, body)) if params.len() == args.len() => {
                let mut forwarded: Vec<Alias> = if let_ops.contains(&(Arc::as_ptr(body) as usize)) {
                    aliases
                        .iter()
                        .filter(|alias| !params.contains(&alias.name))
                        .cloned()
                        .collect()
                } else {
                    Vec::new()
                };
                forwarded.extend(
                    params
                        .iter()
                        .zip(args.iter())
                        .filter(|(_, arg)| mentions_target(arg))
                        .map(|(param, arg)| Alias {
                            name: param.clone(),
                            assigns: can_assign(arg, visiting),
                        }),
                );
                forwarded.sort();
                forwarded.dedup();
                enter(name, body, forwarded, visiting)
            }
            _ => false,
        },
        Expr::CustomOp(name, left, right) => recurse(&infix_call(name, left, right), visiting),
        Expr::QualifiedCall(..) => true,
        _ => false,
    }
}
