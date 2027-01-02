use super::Definitions;
use super::bags;
use super::combinatorics::{
    allowed_sizes, at_most_the_empty_subset, permutations, subsets_of_sizes,
};
use super::compare::{
    domains_are_comparable, every_part_contained, lenient_membership, matches_tuple, operands_equal,
};
use super::constant_expressions::{constant_value, keeps_its_value};
use super::error::{EvalError, Result};
use super::except::updated_at;
use super::expansions::with_resolved_instance;
#[cfg(feature = "profiling")]
use super::global_state::PROFILING_STATS;
use super::global_state::{
    CHECKER_STATS, PARAMETERIZED_INSTANCES, RESOLVED_INSTANCES, RNG, TLC_STATE, current_trace,
    effects_silenced, is_named_register, note_effect, note_register_read, note_register_set,
    note_stats_read, tlc_config_record, tlc_get_or_default, tlc_stats_record,
};
use super::helpers::{
    Sequence, TestedSet, apply_fn_value, as_record, eval_bool, eval_elements, eval_int, eval_set,
    eval_tuple, function_map, in_set_symbolic, is_structural_set_expr, is_symbolic_set_expr,
    subseq_range,
};
use super::infinite_sets::{self, is_infinite, undecided};
use super::operator_calls::{applied_call, repeated_parameters};
use super::recursive::{
    FunctionDefinition, apply_function, apply_function_anew, function_definition, function_value,
    function_value_anew, with_function,
};
use super::search_reads::within_replacement;
use super::set_facts;
use crate::ast::{
    CommunityOperator, Env, Expr, OLD_VALUE, Quantifier, TlcExtOperator, TuplePattern, Unmatched,
    Value,
};
use crate::checker::format_value;
use crate::lazy_value::LazySet;
use crate::substitution::{angle_action_step, substitute_expr};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub(crate) const STACK_RED_ZONE: usize = 512 * 1024;
pub(crate) const STACK_GROWTH: usize = 8 * 1024 * 1024;

/// `items` sorted as TLC's `SortSeq` sorts them: an insertion sort that moves
/// each element left past every earlier one it precedes, stopping at the first
/// error. A comparator that is not an order gives TLC's result too.
fn insertion_sort(
    items: Vec<Value>,
    precedes: &mut dyn FnMut(&Value, &Value) -> Result<bool>,
) -> Result<Vec<Value>> {
    let mut sorted: Vec<Value> = Vec::with_capacity(items.len());
    for item in items {
        let mut index = sorted.len();
        while index > 0 && precedes(&item, &sorted[index - 1])? {
            index -= 1;
        }
        sorted.insert(index, item);
    }
    Ok(sorted)
}
/// `name(args)` for an operator passed by name (`IsEven`, `M!Odd`), as a higher-order
/// built-in such as `SelectSeq` applies its operator argument.
pub(crate) fn operator_call(operator: &Expr, args: Vec<Expr>) -> Option<Expr> {
    match operator {
        Expr::Var(name) => Some(Expr::FnCall(name.clone(), args)),
        Expr::QualifiedCall(instance, name, instance_args) if instance_args.is_empty() => {
            Some(Expr::QualifiedCall(instance.clone(), name.clone(), args))
        }
        _ => None,
    }
}
/// The value of `expr`. A comparison of two sets or functions that their parts did
/// not decide, wherever the evaluation made it, is an error here.
pub fn eval(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    #[cfg(test)]
    crate::work::count(crate::work::Work::Evaluation);
    match expr {
        Expr::Lit(value) => return Ok(value.clone()),
        Expr::Var(name) => {
            if let Some(value) = env.get(name) {
                return Ok(value.clone());
            }
        }
        Expr::FnApp(..) | Expr::RecordAccess(..) => {
            if let Some(value) = held_value(expr, env) {
                return Ok(value.clone());
            }
        }
        _ => {}
    }
    let value = stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || eval_inner(expr, env, defs));
    match crate::lazy_value::take_undecided() {
        Some(infinite) => Err(undecided("an equality", &infinite)),
        None => value,
    }
}

/// The value of `expr` where `env` holds it: a literal, a bound name, or an entry such as `f[i]`
/// or `f[g[i]].r` of a bound function. `None` when it has to be evaluated, or has no value.
pub(crate) fn held_value<'e>(expr: &'e Expr, env: &'e Env) -> Option<&'e Value> {
    match expr {
        Expr::Lit(value) => Some(value),
        Expr::Var(name) => env.get(name),
        Expr::RecordAccess(record, field) => match held_value(record, env)? {
            Value::Record(fields) => fields.get(field),
            _ => None,
        },
        Expr::FnApp(function, argument) => {
            let function = held_value(function, env)?;
            match (function, held_value(argument, env)?) {
                (Value::Tuple(items), Value::Int(index)) => {
                    items.get(usize::try_from(*index).ok()?.checked_sub(1)?)
                }
                (Value::Record(fields), Value::Str(field)) => fields.get(field),
                (
                    Value::Fn(entries),
                    key @ (Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_)),
                ) => entries.get(key),
                _ => None,
            }
        }
        _ => None,
    }
}

fn floor_div(a: i64, b: i64) -> Option<i64> {
    let q = a.checked_div(b)?;
    let r = a % b;
    if r != 0 && (r < 0) != (b < 0) {
        Some(q - 1)
    } else {
        Some(q)
    }
}

fn floor_mod(a: i64, b: i64) -> i64 {
    let r = a.checked_rem(b).unwrap_or(0);
    if r != 0 && (r < 0) != (b < 0) {
        r + b
    } else {
        r
    }
}

/// A conjunct of `UNCHANGED <<n1, n2, ...>>` once split as TLC splits it.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum UnchangedPart {
    /// A name that is not a definition, left unchanged as `v' = v`.
    Variable(Arc<str>),
    /// Any other component `e`, left unchanged as `e' = e`.
    Expression(Expr),
}

impl UnchangedPart {
    /// The conjunct as an equation between its next-state and current values.
    pub(crate) fn equation(&self) -> Expr {
        match self {
            UnchangedPart::Variable(name) => Expr::Eq(
                Box::new(Expr::Prime(name.clone())),
                Box::new(Expr::Var(name.clone())),
            ),
            UnchangedPart::Expression(expr) => Expr::Eq(
                Box::new(crate::substitution::prime_distribute(expr, &[])),
                Box::new(expr.clone()),
            ),
        }
    }
}

/// The conjuncts `UNCHANGED <<n1, n2, ...>>` stands for: a tuple splits into its
/// components, nested to any depth, and a definition without parameters whose body
/// is a name or a tuple into its body (`tvars == <<vars, l>>` with
/// `vars == <<x, y>>`, or an instance's `vars == <<y, z>>` with `y` substituted by
/// `f[1] + f[2]`); a name that is no definition is a variable, listed once, and
/// any other component (a record- or function-valued definition, an expression a
/// variable was substituted by, a definition met again inside its own unfolding)
/// is compared whole.
pub(crate) fn unchanged_parts(names: &[Arc<str>], defs: &Definitions) -> Vec<UnchangedPart> {
    let mut parts = Vec::new();
    for name in names {
        split_unchanged(&Expr::Var(name.clone()), defs, &mut Vec::new(), &mut parts);
    }
    parts
}

/// The variables among [`unchanged_parts`].
pub(crate) fn expand_unchanged_vars(vars: &[Arc<str>], defs: &Definitions) -> Vec<Arc<str>> {
    unchanged_parts(vars, defs)
        .into_iter()
        .filter_map(|part| match part {
            UnchangedPart::Variable(name) => Some(name),
            UnchangedPart::Expression(_) => None,
        })
        .collect()
}

fn split_unchanged(
    expr: &Expr,
    defs: &Definitions,
    unfolding: &mut Vec<Arc<str>>,
    parts: &mut Vec<UnchangedPart>,
) {
    match expr {
        Expr::Var(name) => match defs.get(name) {
            Some((params, body))
                if params.is_empty()
                    && !unfolding.contains(name)
                    && matches!(body.as_ref(), Expr::Var(_) | Expr::TupleLit(_)) =>
            {
                unfolding.push(name.clone());
                split_unchanged(body, defs, unfolding, parts);
                unfolding.pop();
            }
            Some(_) => parts.push(UnchangedPart::Expression(expr.clone())),
            None => {
                let part = UnchangedPart::Variable(name.clone());
                if !parts.contains(&part) {
                    parts.push(part);
                }
            }
        },
        Expr::TupleLit(items) => {
            for item in items {
                split_unchanged(item, defs, unfolding, parts);
            }
        }
        other => parts.push(UnchangedPart::Expression(other.clone())),
    }
}

/// Whether `name`, bound to `binding`, must be substituted into `body`:
/// `binding` primes a variable and `body` reads `name` inside an `ENABLED`, which
/// binds that variable ([`super::ast_utils::enabled_reads`]), in `body` or in an
/// operator of `defs` it passes `name` to.
fn primed_binding_read_by_enabled(
    name: &Arc<str>,
    binding: &Expr,
    body: &Expr,
    defs: &Definitions,
) -> bool {
    super::global_state::enabled_in_run()
        && has_prime(binding, defs)
        && super::ast_utils::enabled_reads(body, name, defs)
}

/// [`super::ast_utils::contains_prime_syntactically`] for a part of what `defs` are in scope
/// of, looked for once when the run knows it.
fn has_prime(expr: &Expr, defs: &Definitions) -> bool {
    let search = || super::ast_utils::contains_prime_syntactically(expr);
    !matches!(expr, Expr::Lit(_) | Expr::Var(_))
        && match super::expansions::part_of(expr, defs) {
            Some(part) => part.has_prime(search),
            None => search(),
        }
}

/// Whether an argument of a call of `body` must be substituted for its parameter
/// because the argument primes a variable an `ENABLED` of `body` binds
/// ([`primed_binding_read_by_enabled`]).
fn primed_argument_read_by_enabled(
    params: &[Arc<str>],
    args: &[Expr],
    body: &Expr,
    defs: &Definitions,
) -> bool {
    params
        .iter()
        .zip(args)
        .any(|(param, arg)| primed_binding_read_by_enabled(param, arg, body, defs))
}

/// `body` evaluated with `params` replaced by `args` as expressions rather than
/// bound to their values: for an argument that is an operator, or that refers to a
/// primed variable without a value yet. One that uses an instance a `LET` declares is given
/// as its value ([`super::walk::arguments_of_call`]). One for a parameter that `body` uses
/// often is evaluated once in each state instead, unless an `ENABLED` in `body` has next
/// states of its own.
fn eval_substituted(
    body: &Arc<Expr>,
    params: &[Arc<str>],
    args: &[Expr],
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let args = super::walk::arguments_of_call(params, body, args, env, (defs, defs));
    match ArgumentVariables::of(params, body, &args, env, (defs, defs)) {
        Some(variables) => {
            let applied = applied_call(body, params, &variables.args);
            variables.inside(env, |env| eval(&applied, env, defs))
        }
        None => eval(&applied_call(body, params, &args), env, defs),
    }
}

/// The arguments of a call of which some, written out for a parameter that is used often,
/// would multiply with every operator they go through. Each of these is evaluated once in the
/// current state and once in the next one instead, and is a name with these values, which the
/// evaluator takes for one more variable.
pub(super) struct ArgumentVariables {
    pub args: Vec<Expr>,
    /// The state variables and these names.
    vars: Vec<Arc<str>>,
    values: Vec<(Arc<str>, Value)>,
}

impl ArgumentVariables {
    /// Whether [`ArgumentVariables::of`] can give some in any state.
    pub(super) fn are_possible(
        params: &[Arc<str>],
        body: &Arc<Expr>,
        args: &[Expr],
        (defs, body_defs): (&Definitions, &Definitions),
    ) -> bool {
        let is_long = |(arg, is_repeated): (&Expr, &bool)| {
            *is_repeated && !matches!(arg, Expr::Var(_) | Expr::Lit(_))
        };
        args.iter()
            .zip(repeated_parameters(body, params).iter())
            .any(is_long)
            && !crate::substitution::has_let_instance()
            && !super::ast_utils::needs_written_arguments(body, body_defs)
            && !args
                .iter()
                .any(|arg| super::ast_utils::needs_written_arguments(arg, defs))
    }

    /// `None` when no argument of the call of `body` is one, as where the next state is not
    /// known, or where the call [`super::ast_utils::needs_written_arguments`]. `args` are read
    /// with the first definitions and `body` with the second.
    pub(super) fn of(
        params: &[Arc<str>],
        body: &Arc<Expr>,
        args: &[Expr],
        env: &mut Env,
        (defs, body_defs): (&Definitions, &Definitions),
    ) -> Option<Self> {
        if !Self::are_possible(params, body, args, (defs, body_defs)) {
            return None;
        }
        let repeated = repeated_parameters(body, params);
        let mut variables = Self {
            args: args.to_vec(),
            vars: super::global_state::state_vars_in_scope()?,
            values: Vec::new(),
        };
        for (place, _) in repeated.iter().enumerate().filter(|(_, is)| **is) {
            if let Some((value, next)) = values_in_both_states(&args[place], env, defs) {
                let name =
                    crate::substitution::name_as_variable(&params[place], variables.vars.len());
                variables.args[place] = Expr::Var(name.clone());
                variables.vars.push(name.clone());
                let primed = crate::intern::primed_name(&name);
                variables.values.extend([(name, value), (primed, next)]);
            }
        }
        (!variables.values.is_empty()).then_some(variables)
    }

    /// `evaluate` run where the names have their values.
    pub(super) fn inside<T>(self, env: &mut Env, evaluate: impl FnOnce(&mut Env) -> T) -> T {
        let mut names = Vec::with_capacity(self.values.len());
        for (name, value) in self.values {
            names.push(name.clone());
            env.insert(name, value);
        }
        let result = super::global_state::with_state_vars(&self.vars, || evaluate(env));
        for name in &names {
            env.remove(name);
        }
        result
    }
}

/// The values of the argument `arg` in the current state and in the next one, for a name that
/// is primed like a variable. `None` for a name or a literal, which are as short written out,
/// for an operator, for one that [`super::operator_calls::may_be_costly`] where the body does
/// not reach it, and where one of the values is not known.
fn values_in_both_states(arg: &Expr, env: &mut Env, defs: &Definitions) -> Option<(Value, Value)> {
    let is_written = matches!(arg, Expr::Var(_) | Expr::Lit(_))
        || super::ast_utils::is_operator_reference(arg, env, defs)
        || super::ast_utils::holds_prime(arg, defs)
        || super::operator_calls::may_be_costly(arg, defs);
    if is_written {
        return None;
    }
    let value = eval(arg, env, defs).ok()?;
    let next = in_next_state(&"the argument", env, |env| eval(arg, env, defs)).ok()?;
    Some((value, next))
}

/// The value of the argument `arg` of a call when it uses an instance a `LET` declares: the
/// `WITH` expressions of the instance find the names around the call by name, which the
/// binders of the operator called can take. `None` for an argument that uses none, that is
/// an operator, that primes a variable or that has no value here.
pub(crate) fn value_of_let_instance(arg: &Expr, env: &mut Env, defs: &Definitions) -> Option<Expr> {
    let has_value = crate::substitution::uses_let_instance(arg)
        && !super::ast_utils::is_operator_reference(arg, env, defs)
        && !super::ast_utils::holds_prime(arg, defs);
    has_value
        .then(|| eval(arg, env, defs).ok().map(Expr::Lit))
        .flatten()
}

/// `body` of a `LET` evaluated with `name` replaced by its value `binding`, as
/// [`eval_substituted`] does for a call.
fn eval_let_substituted(
    name: &Arc<str>,
    binding: &Expr,
    body: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let_substituted(name, binding, body, env, defs, eval)
}

/// `evaluate` with the `body` of a `LET` in which `name` is replaced by `binding`, and with
/// what an instance a `LET` declares reads as `name` bound to the value of `binding`, or to
/// why it has none here ([`with_unevaluated`]).
pub(crate) fn let_substituted<T>(
    name: &Arc<str>,
    binding: &Expr,
    body: &Expr,
    env: &mut Env,
    defs: &Definitions,
    evaluate: impl FnOnce(&Expr, &mut Env, &Definitions) -> T,
) -> T {
    if let Some(operator) = super::ast_utils::operator_primed_by_instance(name, binding, body, defs)
    {
        let body = Expr::Let(name.clone(), Box::new(operator), Box::new(body.clone()));
        return evaluate(&body, env, defs);
    }
    let subs = [(name.clone(), binding.clone())];
    let (body, read) = crate::substitution::called(body, &subs, &|_| false);
    let Some((name, binding)) = read.first() else {
        return evaluate(&body, env, defs);
    };
    let (shadowed, result) = match eval(binding, env, defs) {
        Ok(value) => {
            let shadowed = env.insert(name.clone(), value);
            (shadowed, evaluate(&body, env, defs))
        }
        Err(error) => {
            let shadowed = env.remove(name);
            let evaluate = |defs: &Definitions| evaluate(&body, env, defs);
            let result = with_unevaluated(name, binding, error, defs, evaluate);
            (shadowed, result)
        }
    };
    match shadowed {
        Some(value) => env.insert(name.clone(), value),
        None => env.remove(name),
    };
    result
}

/// `evaluate` with what an instance a `LET` declares reads as `name`, which has no value in
/// the environment: `binding`, which raised `error`. When that is a variable without its next
/// value yet, `name` is a definition, evaluated where it is read. Any other error is raised
/// where `name` is read, as in TLC, which evaluates a `LET` only there.
pub(crate) fn with_unevaluated<T>(
    name: &Arc<str>,
    binding: &Expr,
    error: EvalError,
    defs: &Definitions,
    evaluate: impl FnOnce(&Definitions) -> T,
) -> T {
    let mut defs = defs.clone();
    let waits = matches!(error, EvalError::UndefinedVar { .. })
        && !super::ast_utils::mentions(binding, name);
    if waits {
        defs.insert(name.clone(), (Vec::new(), Arc::new(binding.clone())));
        return evaluate(&defs);
    }
    defs.remove(name);
    super::global_state::with_deferred_errors(vec![(name.clone(), error)], || evaluate(&defs))
}

/// `body` with `params` bound to `args`, evaluated with `arg_defs` in the caller's
/// environment. An argument that fails to evaluate is deferred
/// ([`deferred_argument`]), so its error is raised only where the body uses it, as
/// in TLC; the others are bound to their values, each evaluated once.
fn eval_call<A: std::borrow::Borrow<Expr>>(
    body: &Arc<Expr>,
    params: &[Arc<str>],
    args: &[A],
    env: &mut Env,
    arg_defs: &Definitions,
    body_defs: &Definitions,
    in_instance: bool,
) -> Result<Value> {
    if let Expr::TLCExt(TlcExtOperator::Defer, _) = body.as_ref() {
        return Ok(Value::Bool(true));
    }
    let mut arg_vals = Vec::with_capacity(params.len());
    let mut deferred = Vec::new();
    for (param, arg) in params.iter().zip(args) {
        let arg_expr = arg.borrow();
        match eval(arg_expr, env, arg_defs) {
            Ok(value) => arg_vals.push((param.clone(), value)),
            Err(e) if super::ast_utils::contains_prime_ref(arg_expr, arg_defs) => {
                if in_instance {
                    if is_undefined_in_specification(&e) {
                        return Err(e);
                    }
                    deferred.push((param.clone(), Deferred::Error(e)));
                    continue;
                }
                let owned: Vec<Expr> = args.iter().map(|arg| arg.borrow().clone()).collect();
                return eval_substituted(body, params, &owned, env, body_defs);
            }
            Err(e) => match deferred_argument(&e, arg_expr, env, arg_defs) {
                Some(lazy) => deferred.push((param.clone(), lazy)),
                None => return Err(e),
            },
        }
    }
    let deferred_body;
    let deferred_defs;
    let mut prevs = Vec::with_capacity(params.len());
    let (body, body_defs, errors) = if deferred.is_empty() {
        (body.as_ref(), body_defs, Vec::new())
    } else {
        let DeferredBody {
            body,
            defs,
            errors,
            kept,
        } = with_deferred_definitions(body, deferred, env, body_defs);
        prevs.extend(kept.into_iter().map(|param| {
            let shadowed = env.remove(&param);
            (param, shadowed)
        }));
        deferred_body = body;
        deferred_defs = defs;
        (
            &deferred_body,
            deferred_defs.as_ref().unwrap_or(body_defs),
            errors,
        )
    };
    for (param, val) in arg_vals {
        prevs.push((param.clone(), env.insert(param, val)));
    }
    let result = super::global_state::with_deferred_errors(errors, || eval(body, env, body_defs));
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

/// How an operator argument or a `LET` definition that failed to evaluate takes
/// the place of its parameter.
enum Deferred {
    /// The expression, evaluated where the body uses it.
    Expression(Expr),
    /// The error, raised where the body uses it.
    Error(EvalError),
}

/// A body whose deferred parameters are renamed to fresh names, except `kept`, which
/// must have no value while the body is evaluated: `defs`, when a
/// new deferred expression needed it, extends the definitions with one
/// zero-parameter definition per such expression, and `errors` holds each
/// deferred error under its name, for [`super::global_state::with_deferred_errors`].
struct DeferredBody {
    body: Expr,
    defs: Option<Definitions>,
    errors: Vec<(Arc<str>, EvalError)>,
    kept: Vec<Arc<str>>,
}

/// `body` with each deferred parameter renamed to a fresh name: a deferred
/// expression is shared by every use. A deferred expression that is already a
/// name (the previous level's definition, through recursion) is used as it is,
/// so `defs` is extended only for a new expression. A parameter that an instance a
/// `LET` declares can read keeps its name, which spares a copy of the instance at each
/// call, unless the expression deferred for it is one of that name.
fn with_deferred_definitions(
    body: &Expr,
    deferred: Vec<(Arc<str>, Deferred)>,
    env: &Env,
    defs: &Definitions,
) -> DeferredBody {
    let mut extended: Option<Definitions> = None;
    let mut errors = Vec::new();
    let mut renames = Vec::with_capacity(deferred.len());
    let mut kept = Vec::new();
    for (param, deferral) in deferred {
        let is_its_own = matches!(&deferral, Deferred::Expression(expr)
            if super::ast_utils::mentions(expr, &param));
        if !is_its_own && crate::substitution::is_read_by_instance(&param, body) {
            match deferral {
                Deferred::Expression(expr) => {
                    let extended = extended.get_or_insert_with(|| defs.clone());
                    extended.insert(param.clone(), (Vec::new(), Arc::new(expr)));
                }
                Deferred::Error(error) => {
                    if defs.contains_key(&param) {
                        let extended = extended.get_or_insert_with(|| defs.clone());
                        extended.remove(&param);
                    }
                    errors.push((param.clone(), error));
                }
            }
            kept.push(param);
            continue;
        }
        let name = match deferral {
            Deferred::Expression(Expr::Var(name)) => name,
            Deferred::Expression(expr) => {
                let extended = extended.get_or_insert_with(|| defs.clone());
                let base = super::ast_utils::deferred_definition_base(&param);
                let fresh = crate::substitution::fresh_name(&base, |name| {
                    extended.contains_key(name) || env.contains_key(name)
                });
                extended.insert(fresh.clone(), (Vec::new(), Arc::new(expr)));
                fresh
            }
            Deferred::Error(error) => {
                let fresh = super::global_state::deferred_error_name(&param);
                errors.push((fresh.clone(), error));
                fresh
            }
        };
        renames.push((param, Expr::Var(name)));
    }
    DeferredBody {
        body: substitute_expr(body, &renames),
        defs: extended,
        errors,
        kept,
    }
}

/// The unprimed operator argument or `LET` definition `expr`, which raised
/// `error`, deferred so it is an error only where it is used, as in TLC.
///
/// It is deferred as an expression, evaluated where it is used, when it reads no
/// `@` and calls no definition: every name the environment binds is replaced by
/// its value, so no binder of the body can capture it, and a state variable
/// without a value yet keeps its name. Otherwise the error itself is deferred:
/// `@` would refer to an `EXCEPT` of the body, and a definition it calls is
/// looked up by name and reads names when called, which the body could shadow or
/// rebind; evaluated where it was written, the expression fails as it did here.
///
/// `None`, to raise the error now, for an undefined name other than a primed or
/// state variable (SANY rejects it wherever it is), and for a primed or state
/// variable without a value that the expression cannot wait for. A failing
/// argument with a primed variable is substituted instead ([`eval_call`]), or its error is
/// deferred when the operator is one of an instance, which has other names in scope.
fn deferred_argument(
    error: &EvalError,
    expr: &Expr,
    env: &Env,
    defs: &Definitions,
) -> Option<Deferred> {
    if is_undefined_in_specification(error) {
        return None;
    }
    let has_no_value_yet = matches!(error, EvalError::UndefinedVar { .. });
    let closed = closed_over(expr, env);
    let calls_definition = |node: &Expr| match node {
        Expr::Var(name) | Expr::FnCall(name, _) => {
            defs.contains_key(name)
                && (!name.contains('$')
                    || crate::ast::is_local_key(name)
                    || crate::config::is_target_copy(name))
        }
        Expr::QualifiedCall(..) | Expr::CustomOp(..) => true,
        _ => false,
    };
    let must_evaluate_here = super::ast_utils::expr_contains(expr, &Expr::OldValue)
        || super::ast_utils::refers_through_definitions(&closed, defs, &calls_definition);
    match (must_evaluate_here, has_no_value_yet) {
        (false, _) => Some(Deferred::Expression(closed)),
        (true, false) => Some(Deferred::Error(error.clone())),
        (true, true) => None,
    }
}

/// Whether `error` is about a name that is neither a state variable nor primed, which SANY
/// rejects wherever it is.
fn is_undefined_in_specification(error: &EvalError) -> bool {
    match error {
        EvalError::UndefinedVar { name, .. } => {
            !name.ends_with('\'')
                && !super::global_state::with_state_vars_in_scope(|vars| {
                    vars.is_some_and(|vars| vars.contains(name))
                })
        }
        _ => false,
    }
}

/// `expr` with every unprimed name the environment binds replaced by its value.
fn closed_over(expr: &Expr, env: &Env) -> Expr {
    let bound: Vec<(Arc<str>, Expr)> = env
        .iter()
        .filter(|(name, _)| !name.ends_with('\''))
        .map(|(name, value)| (name.clone(), Expr::Lit(value.clone())))
        .collect();
    substitute_expr(expr, &bound)
}

/// `evaluate` run as `Op'` for an operator `Op` without parameters, in the next
/// state: with every state variable bound to its next-state value, so the
/// operators it calls, with or without parameters, see the next state too. When
/// the state variables are known ([`super::global_state::with_state_vars`]), one
/// that has no next-state value yet is unbound while the body is evaluated, so
/// reading it fails, as in TLC; otherwise the state variables are taken to be the
/// names the environment holds a next-state value for. An operator that reads no state
/// variable has its value before any of them has a next-state value.
fn in_next_state(
    name: &dyn std::fmt::Display,
    env: &mut Env,
    evaluate: impl FnOnce(&mut Env) -> Result<Value>,
) -> Result<Value> {
    let known = super::global_state::state_vars_in_scope();
    let are_known = known.is_some();
    let vars = known.unwrap_or_else(|| {
        env.keys()
            .filter_map(|key| key.strip_suffix('\'').map(crate::intern::intern))
            .filter(|base| env.contains_key(base))
            .collect()
    });
    let primed: Vec<Arc<str>> = vars.iter().map(|v| crate::intern::primed_name(v)).collect();
    let has_next_state = primed.iter().any(|p| env.contains_key(p));
    let no_next_state = || {
        EvalError::domain_error(format!(
            "cannot evaluate `{name}'`: no next-state values are in scope"
        ))
    };
    if !has_next_state && !are_known {
        return Err(no_next_state());
    }
    let saved: Vec<(Arc<str>, Option<Value>)> = vars
        .iter()
        .chain(&primed)
        .map(|key| (key.clone(), env.get(key).cloned()))
        .collect();
    super::global_state::enter_next_state(env);
    let mut unassigned = Vec::new();
    for (var, primed_var) in vars.iter().zip(&primed) {
        match env.remove(primed_var) {
            Some(next) => {
                env.insert(var.clone(), next);
            }
            None => {
                env.remove(var);
                unassigned.push(var.as_ref());
            }
        }
    }
    let result = super::global_state::at_next_level(|| {
        super::recursive::without_active_functions(|| evaluate(env))
    });
    super::global_state::leave_next_state();
    for (key, value) in saved {
        match value {
            Some(value) => {
                env.insert(key, value);
            }
            None => {
                env.remove(&key);
            }
        }
    }
    result.map_err(|error| {
        if unassigned.is_empty() {
            error
        } else if !has_next_state {
            no_next_state()
        } else {
            EvalError::domain_error(format!(
                "cannot evaluate `{name}'`: {} has no next-state value here ({error})",
                unassigned.join(", ")
            ))
        }
    })
}

/// Kept small so that it is inlined into [`eval`]: a call here is one more for
/// every node evaluated.
#[inline]
fn eval_inner(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    if keeps_its_value(expr) {
        return eval_costly(expr, env, defs);
    }
    eval_node(expr, env, defs)
}

#[inline(never)]
fn eval_costly(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    constant_value(expr, env, defs, |env| eval_node(expr, env, defs))
}

/// Evaluates one node by handing it to the function for its kind. Each kind
/// has its own function so that the frame of this recursive function stays
/// small: an unoptimized build reserves a stack slot for every local of every
/// arm of a `match`, which made each nested evaluation take about 100 KiB of
/// stack when the arms were written inline.
pub(super) fn eval_node(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    #[cfg(feature = "profiling")]
    PROFILING_STATS.with(|s| s.borrow_mut().eval_calls += 1);

    match expr {
        Expr::Lit(v) => Ok(v.clone()),

        Expr::Var(name) => var_value(name, env, defs),

        Expr::Prime(name) => prime_value(name, env, defs),

        Expr::And(l, r) => and_value(l, r, env, defs),

        Expr::Or(l, r) => or_value(l, r, env, defs),

        Expr::Not(e) => not_value(e, env, defs),

        Expr::Implies(l, r) => implies_value(l, r, env, defs),

        Expr::Equiv(l, r) => equiv_value(l, r, env, defs),

        Expr::Eq(l, r) => eq_value(l, r, env, defs),

        Expr::Neq(l, r) => neq_value(l, r, env, defs),

        Expr::In(elem, set) => in_value(elem, set, env, defs),

        Expr::NotIn(elem, set) => not_in_value(elem, set, env, defs),

        Expr::Add(l, r) => add_value(l, r, env, defs),

        Expr::Sub(l, r) => sub_value(l, r, env, defs),

        Expr::Mul(l, r) => mul_value(l, r, env, defs),

        Expr::Div(l, r) => div_value(l, r, env, defs),

        Expr::Mod(l, r) => mod_value(l, r, env, defs),

        Expr::BitwiseAnd(l, r) => bitwise_and_value(l, r, env, defs),

        Expr::TransitiveClosure(rel_expr) => transitive_closure_value(rel_expr, env, defs),

        Expr::ReflexiveTransitiveClosure(rel_expr) => {
            reflexive_transitive_closure_value(rel_expr, env, defs)
        }

        Expr::ActionCompose(_, _) => Err(EvalError::domain_error(
            "action composition (\\cdot) cannot be evaluated in explicit-state model checking",
        )),

        Expr::Exp(base, exp) => exp_value(base, exp, env, defs),

        Expr::Neg(e) => neg_value(e, env, defs),

        Expr::Lt(l, r) => lt_value(l, r, env, defs),

        Expr::Le(l, r) => le_value(l, r, env, defs),

        Expr::Gt(l, r) => gt_value(l, r, env, defs),

        Expr::Ge(l, r) => ge_value(l, r, env, defs),

        Expr::SetEnum(elems) => set_enum_value(elems, env, defs),

        Expr::SetRange(lo, hi) => set_range_value(lo, hi, env, defs),

        Expr::SetFilter(var, domain, predicate) => {
            set_filter_value(var, domain, predicate, env, defs)
        }

        Expr::SetMap(var, domain, body) => set_map_value(var, domain, body, env, defs),

        Expr::Union(l, r) => union_value(l, r, env, defs),

        Expr::Intersect(l, r) => intersect_value(l, r, env, defs),

        Expr::SetMinus(l, r) => set_minus_value(l, r, env, defs),

        Expr::Cartesian(operands) => cartesian_value(operands, env, defs),

        Expr::Subset(l, r) => subset_value(l, r, env, defs),

        Expr::Powerset(e) => powerset_value(e, env, defs),

        Expr::Cardinality(e) => cardinality_value(e, env, defs),

        Expr::IsFiniteSet(e) => is_finite_set_value(e, env, defs),

        Expr::BigUnion(e) => big_union_value(e, env, defs),

        Expr::Exists(var, domain, body) => exists_value(var, domain, body, env, defs),

        Expr::Forall(var, domain, body) => forall_value(var, domain, body, env, defs),

        Expr::Choose(var, domain, body) => choose_value(var, domain, body, env, defs),

        Expr::Unbounded(quantifier @ (Quantifier::Forall | Quantifier::Exists), var) => {
            let var = crate::ast::written_name(var);
            Err(EvalError::domain_error(format!(
                "attempted to evaluate the unbounded {quantifier} {var} : ..., which TLC does not \
                 evaluate: bound it ({quantifier} {var} \\in S : ...)"
            )))
        }
        Expr::Unbounded(quantifier, var) => {
            let var = crate::ast::written_name(var);
            Err(EvalError::domain_error(format!(
                "attempted to evaluate the temporal quantifier {quantifier} {var} : ..., which TLC \
                 cannot handle"
            )))
        }

        Expr::ChooseUnbounded(var, _) => {
            let var = crate::ast::written_name(var);
            Err(EvalError::domain_error(format!(
                "attempted to evaluate the unbounded CHOOSE {var} : ..., which TLC does not evaluate: \
                 bound it (CHOOSE {var} \\in S : ...) or override its definition with a model value in the cfg"
            )))
        }

        Expr::FnApp(f, arg) => fn_app_value(f, arg, env, defs),

        Expr::Lambda(_params, _body) => Err(EvalError::domain_error(
            "lambda expression cannot be evaluated directly; must be applied",
        )),

        Expr::FnDef(param, domain, body) => fn_def_value(param, domain, body, env, defs),

        Expr::FnCall(name, args) => fn_call_value(name, args, env, defs),

        Expr::FnMerge(left, right) => fn_merge_value(left, right, env, defs),

        Expr::SingleFn(key, val) => single_fn_value(key, val, env, defs),

        Expr::CustomOp(name, left, right) => custom_op_value(name, left, right, env, defs),

        Expr::Except(f, updates) => except_value(f, updates, env, defs),

        Expr::Unparsed(unparsed) => Err(EvalError::unparsed(unparsed)),

        Expr::OldValue => old_value_value(env),

        Expr::Domain(f) => domain_value(f, env, defs),

        Expr::FunctionSet(domain, codomain) => function_set_value(domain, codomain, env, defs),

        Expr::RecordLit(fields) => record_lit_value(fields, env, defs),

        Expr::RecordSet(fields) => record_set_value(fields, env, defs),

        Expr::RecordAccess(rec, field) => record_access_value(rec, field, env, defs),

        Expr::TupleLit(elems) => tuple_lit_value(elems, env, defs),

        Expr::TupleAccess(tup, idx) => tuple_access_value(tup, *idx, env, defs),

        Expr::MatchesTuple(value, pattern, unmatched, later) => {
            let value = eval(value, env, defs)?;
            matches_tuple(&value, pattern, *unmatched)
                .or_else(|error| {
                    nothing_bound(later, env, defs)
                        .then_some(false)
                        .ok_or(error)
                })
                .map(Value::Bool)
        }

        Expr::Len(seq) => Ok(Value::Int(
            Sequence::from_value(eval(seq, env, defs)?)?.len() as i64,
        )),

        Expr::Head(seq) => head_value(seq, env, defs),

        Expr::Tail(seq) => tail_value(seq, env, defs),

        Expr::Append(seq, elem) => append_value(seq, elem, env, defs),

        Expr::Concat(seq1, seq2) => concat_value(seq1, seq2, env, defs),

        Expr::SubSeq(seq, start, end) => sub_seq_value(seq, start, end, env, defs),

        Expr::SelectSeq(seq, test) => select_seq_value(seq, test, env, defs),

        Expr::SeqSet(items) => infinite_sets::sequences(eval(items, env, defs)?),

        Expr::Print(val, result) => print_value(val, result, env, defs),

        Expr::Assert(cond, msg) => assert_value(cond, msg, env, defs),

        Expr::JavaTime => Err(EvalError::domain_error(
            "JavaTime is dumb, use SystemTime instead",
        )),

        Expr::SystemTime => system_time_value(),

        Expr::Permutations(set_expr) => permutations_value(set_expr, env, defs),

        Expr::SortSeq(seq_expr, cmp_expr) => sort_seq_value(seq_expr, cmp_expr, env, defs),

        Expr::PrintT(val) => print_t_value(val, env, defs),

        Expr::TLCToString(val) => t_l_c_to_string_value(val, env, defs),

        Expr::RandomElement(set_expr) => random_element_value(set_expr, env, defs),

        Expr::TLCGet(idx_expr) => t_l_c_get_value(idx_expr, env, defs),

        Expr::TLCSet(idx_expr, val_expr) => t_l_c_set_value(idx_expr, val_expr, env, defs),

        Expr::Any => Err(EvalError::domain_error(
            "Any cannot be evaluated directly, only used in membership tests",
        )),

        Expr::TLCEval(val) => eval(val, env, defs),

        Expr::TLCExt(operator, args) => match (operator, args.as_slice()) {
            (TlcExtOperator::Trace, []) => current_trace(env),
            (TlcExtOperator::GetOrDefault, [key, default]) => {
                let key = eval(key, env, defs)?;
                let default = eval(default, env, defs)?;
                tlc_get_or_default(&key, default)
            }
            (TlcExtOperator::Defer, _) => Ok(Value::Bool(true)),
            (TlcExtOperator::ModelValue, [name]) => match eval(name, env, defs)? {
                Value::Str(name) => Ok(Value::Model(name)),
                other => Err(EvalError::domain_error(format!(
                    "The argument of ModelValue should be a string, but instead it is: {}",
                    format_value(&other)
                ))),
            },
            _ => Err(EvalError::domain_error(format!(
                "TLCExt operator {operator:?} applied to {} arguments",
                args.len()
            ))),
        },

        Expr::Community(CommunityOperator::Unsupported(operator), _) => {
            Err(EvalError::domain_error(format!(
                "{}!{} is not supported by tla-rs: TLC evaluates it only through a Java override in CommunityModules",
                operator.module, operator.name
            )))
        }

        Expr::Community(
            operator @ (CommunityOperator::FoldSet
            | CommunityOperator::FoldFunction
            | CommunityOperator::FoldFunctionOnSet
            | CommunityOperator::FoldSeq
            | CommunityOperator::FoldBag),
            args,
        ) => super::community::fold(*operator, args, env, defs),

        Expr::Community(operator, args) => community_value(operator, args, env, defs),

        Expr::IsABag(bag_expr) => bags::is_a_bag(bag_expr, env, defs),

        Expr::BagToSet(bag_expr) => bags::bag_to_set(bag_expr, env, defs),

        Expr::SetToBag(set_expr) => bags::set_to_bag(set_expr, env, defs),

        Expr::BagIn(elem_expr, bag_expr) => bags::bag_in(elem_expr, bag_expr, env, defs),

        Expr::EmptyBag => Ok(Value::func(BTreeMap::new())),

        Expr::BagAdd(left, right) => bags::bag_add(left, right, env, defs),

        Expr::BagSub(left, right) => bags::bag_sub(left, right, env, defs),

        Expr::BagUnion(bags_expr) => bags::bag_union(bags_expr, env, defs),

        Expr::SqSubseteq(left, right) => bags::sq_subseteq(left, right, env, defs),

        Expr::SubBag(bag_expr) => bags::sub_bag(bag_expr, env, defs),

        Expr::BagOfAll(expr, bag_expr) => bags::bag_of_all(expr, bag_expr, env, defs),

        Expr::BagCardinality(bag_expr) => bags::bag_cardinality(bag_expr, env, defs),

        Expr::CopiesIn(elem_expr, bag_expr) => bags::copies_in(elem_expr, bag_expr, env, defs),

        Expr::If(cond, then_br, else_br) => if_value(cond, then_br, else_br, env, defs),

        Expr::Let(var, binding, body) => let_value(var, binding, body, env, defs),

        Expr::Case(branches) => case_value(branches, env, defs),

        Expr::Unchanged(vars) => unchanged_value(vars, env, defs),

        Expr::Always(_) => Err(EvalError::domain_error(
            "temporal operator [] (always) reached eval — it should be part of a spec body resolved via cfg SPECIFICATION, not evaluated as a state expression. Use INVARIANT for state-only safety properties.",
        )),

        Expr::Eventually(_) => Err(EvalError::domain_error(
            "temporal operator <> (eventually) reached eval — wrap it in a definition and reference it via cfg PROPERTY (with --check-liveness), don't use it as a state predicate.",
        )),

        Expr::LeadsTo(_, _) => Err(EvalError::domain_error(
            "temporal operator ~> (leads-to) reached eval — wrap it in a definition and reference it via cfg PROPERTY (with --check-liveness), don't use it as a state predicate.",
        )),

        Expr::WeakFairness(_, _) => Err(EvalError::domain_error(
            "temporal operator WF_vars (weak fairness) reached eval — it should be inside the spec body (e.g., `Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)`) referenced by cfg SPECIFICATION, where it is auto-extracted into fairness constraints. WF_vars cannot be used as a state predicate or invariant.",
        )),

        Expr::StrongFairness(_, _) => Err(EvalError::domain_error(
            "temporal operator SF_vars (strong fairness) reached eval — it should be inside the spec body referenced by cfg SPECIFICATION, where it is auto-extracted into fairness constraints. SF_vars cannot be used as a state predicate or invariant.",
        )),

        Expr::BoxAction(_, _) => Err(EvalError::domain_error(
            "temporal operator [A]_v (box action) reached eval — it should be inside the spec body referenced by cfg SPECIFICATION. Cannot be used as a state predicate.",
        )),

        Expr::DiamondAction(action, subscript) => {
            diamond_action_value(action, subscript, env, defs)
        }

        Expr::EnabledOp(action) => enabled_op_value(action, env, defs),
        Expr::InstanceEnabled(bindings, action) => {
            instance_enabled_value(bindings, action, env, defs)
        }

        Expr::QualifiedCall(instance_expr, op, args) => match instance_expr.as_ref() {
            Expr::Var(instance_name) => {
                let (params, body, merged_defs) = RESOLVED_INSTANCES.with(|inst_ref| {
                    let instances = inst_ref.borrow();
                    let instance_defs = instances.get(instance_name).ok_or_else(|| {
                        EvalError::missing_instance(instance_name, defs, "instance")
                    })?;
                    let (params, body) = instance_defs.get(op).ok_or_else(|| {
                        EvalError::domain_error(format!(
                            "operator {} not found in instance {}",
                            crate::ast::name_shown(op),
                            crate::ast::instance_display(instance_name)
                        ))
                    })?;
                    if args.len() != params.len() {
                        return Err(EvalError::domain_error(format!(
                            "{}!{} expects {} args, got {}",
                            crate::ast::instance_display(instance_name),
                            crate::ast::name_shown(op),
                            params.len(),
                            args.len()
                        )));
                    }
                    let merged_defs = with_resolved_instance(defs, instance_name, || {
                        super::with_instance_definitions(defs, instance_name, instance_defs)
                    });
                    Ok((params.clone(), body.clone(), merged_defs))
                })?;
                if super::ast_utils::instance_call_passes_operator(args, env, defs)
                    || super::ast_utils::operator_primes_parameter(&params, &body, &merged_defs)
                    || primed_argument_read_by_enabled(&params, args, &body, &merged_defs)
                {
                    return eval_substituted(&body, &params, args, env, &merged_defs);
                }
                if params.is_empty()
                    && let Some(definition) = FunctionDefinition::of(&body)
                {
                    return function_value(Some(op), &definition, env, &merged_defs);
                }
                eval_call(&body, &params, args, env, defs, &merged_defs, true)
            }
            Expr::FnCall(instance_name, instance_args) => {
                let expected = PARAMETERIZED_INSTANCES.with(|inst_ref| {
                    let instances = inst_ref.borrow();
                    instances
                        .get(instance_name)
                        .map(|instance| instance.params.len())
                });
                let expected = expected.ok_or_else(|| {
                    EvalError::missing_instance(instance_name, defs, "parameterized instance")
                })?;
                if instance_args.len() != expected {
                    return Err(EvalError::domain_error(format!(
                        "parameterized instance {} expects {expected} args, got {}",
                        crate::ast::instance_display(instance_name),
                        instance_args.len()
                    )));
                }
                let vars = super::global_state::state_vars_in_scope();
                let inst_args =
                    super::instance_arguments(instance_args, env, defs, vars.as_deref());
                let instance_defs =
                    super::global_state::parameterized_definitions(instance_name, inst_args)
                        .unwrap_or_default();
                let scoped = crate::ast::instance_key(instance_name, op);
                let (params, body) = instance_defs.get(&scoped).ok_or_else(|| {
                    EvalError::domain_error(format!(
                        "operator {} not found in instance {}",
                        crate::ast::name_shown(op),
                        crate::ast::instance_display(instance_name)
                    ))
                })?;
                if args.len() != params.len() {
                    return Err(EvalError::domain_error(format!(
                        "{}(...)!{} expects {} args, got {}",
                        crate::ast::instance_display(instance_name),
                        crate::ast::name_shown(op),
                        params.len(),
                        args.len()
                    )));
                }
                let merged_defs =
                    super::with_instance_definitions(defs, instance_name, &instance_defs);
                if super::ast_utils::instance_call_passes_operator(args, env, defs)
                    || super::ast_utils::operator_primes_parameter(params, body, &merged_defs)
                    || primed_argument_read_by_enabled(params, args, body, &merged_defs)
                {
                    return eval_substituted(body, params, args, env, &merged_defs);
                }
                eval_call(body, params, args, env, defs, &merged_defs, true)
            }
            Expr::Unparsed(unparsed) => Err(EvalError::unparsed(unparsed)),
            _ => Err(EvalError::domain_error(format!(
                "qualified call requires instance name or parameterized instance call, got {}",
                super::ast_utils::format_selected(instance_expr)
            ))),
        },

        Expr::LabeledAction(_label, action) => eval(action, env, defs),

        Expr::ReplacedConstant(name, definition) => replaced_value(name, definition, env, defs),

        Expr::RandomConstant(name, instance, body) => {
            super::random_constants::value(expr, (name, instance, body), env, defs)
        }
    }
}

/// The value of a use of the constant `name`, which the cfg replaces by `definition`.
#[inline(never)]
fn replaced_value(
    name: &Arc<str>,
    definition: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    within_replacement(name, definition, || {
        super::global_state::at_level_of_constants(|| eval(definition, env, defs))
    })
}

fn var_value(name: &Arc<str>, env: &mut Env, defs: &Definitions) -> Result<Value> {
    if let Some(val) = env.get(name) {
        return Ok(val.clone());
    }
    if let Some((params, body)) = defs.get(name)
        && params.is_empty()
    {
        return match FunctionDefinition::of(body) {
            Some(definition) => function_value(Some(name), &definition, env, defs),
            None => eval(body, env, defs),
        };
    }
    Err(EvalError::undefined_var_with_env(name.clone(), env, defs))
}

fn prime_value(name: &Arc<str>, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let primed = crate::intern::primed_name(name);
    if let Some(val) = env.get(&primed) {
        return Ok(val.clone());
    }
    if let Some((params, body)) = defs.get(name)
        && params.is_empty()
    {
        if let Some(definition) = FunctionDefinition::of(body) {
            if is_rigid_function(&definition, defs) {
                return function_value(Some(name), &definition, env, defs);
            }
            return in_next_state(&crate::ast::written_name(name), env, |env| {
                function_value_anew(Some(name), &definition, env, defs)
            });
        }
        let shown = crate::substitution::PrimedName { name, body };
        return in_next_state(&shown, env, |env| eval(body, env, defs));
    }
    if let Some(value) = env.get(name)
        && super::global_state::is_rigid_name(name)
    {
        return Ok(value.clone());
    }
    Err(EvalError::undefined_var_with_env(primed, env, defs))
}

fn and_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval_bool(l, env, defs)?;
    if !lv {
        return Ok(Value::Bool(false));
    }
    let rv = eval_bool(r, env, defs)?;
    Ok(Value::Bool(rv))
}

fn or_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval_bool(l, env, defs)?;
    if lv {
        return Ok(Value::Bool(true));
    }
    let rv = eval_bool(r, env, defs)?;
    Ok(Value::Bool(rv))
}

fn not_value(e: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let v = eval_bool(e, env, defs)?;
    Ok(Value::Bool(!v))
}

fn implies_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval_bool(l, env, defs)?;
    if !lv {
        return Ok(Value::Bool(true));
    }
    let rv = eval_bool(r, env, defs)?;
    Ok(Value::Bool(rv))
}

fn equiv_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval_bool(l, env, defs)?;
    let rv = eval_bool(r, env, defs)?;
    Ok(Value::Bool(lv == rv))
}

/// `l = r`. A primed variable `l` without a next-state value is an assignment TLC
/// evaluates `r` for first, so an error in `r` is reported ahead of it.
fn eq_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    if let Some(left) = held_value(l, env)
        && let Some(right) = held_value(r, env)
    {
        return Ok(Value::Bool(operands_equal(left, right)?));
    }
    let lv = match (eval(l, env, defs), l) {
        (Ok(value), _) => value,
        (Err(error), Expr::Prime(_)) => {
            return Err(eval(r, env, defs).err().unwrap_or(error));
        }
        (Err(error), _) => return Err(error),
    };
    let rv = eval(r, env, defs)?;
    Ok(Value::Bool(operands_equal(&lv, &rv)?))
}

fn neq_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval(l, env, defs)?;
    let rv = eval(r, env, defs)?;
    Ok(Value::Bool(!operands_equal(&lv, &rv)?))
}

fn in_value(elem: &Expr, set: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    Ok(Value::Bool(expression_in(elem, set, env, defs)?))
}

fn not_in_value(elem: &Expr, set: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    Ok(Value::Bool(!expression_in(elem, set, env, defs)?))
}

fn expression_in(elem: &Expr, set: &Expr, env: &mut Env, defs: &Definitions) -> Result<bool> {
    let ev = eval(elem, env, defs)?;
    lenient_membership(|| in_set_symbolic(&ev, set, env, defs))
}

fn add_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval_int(l, env, defs)?;
    let rv = eval_int(r, env, defs)?;
    lv.checked_add(rv)
        .map(Value::Int)
        .ok_or_else(|| EvalError::domain_error("integer overflow in addition"))
}

fn sub_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval_int(l, env, defs)?;
    let rv = eval_int(r, env, defs)?;
    lv.checked_sub(rv)
        .map(Value::Int)
        .ok_or_else(|| EvalError::domain_error("integer overflow in subtraction"))
}

fn mul_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval_int(l, env, defs)?;
    let rv = eval_int(r, env, defs)?;
    lv.checked_mul(rv)
        .map(Value::Int)
        .ok_or_else(|| EvalError::domain_error("integer overflow in multiplication"))
}

fn div_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval_int(l, env, defs)?;
    let rv = eval_int(r, env, defs)?;
    if rv == 0 {
        return Err(EvalError::division_by_zero());
    }
    floor_div(lv, rv)
        .map(Value::Int)
        .ok_or_else(|| EvalError::domain_error("integer overflow in division"))
}

fn mod_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval_int(l, env, defs)?;
    let rv = eval_int(r, env, defs)?;
    if rv <= 0 {
        return Err(EvalError::domain_error(format!(
            "The second argument of % should be a positive number, but instead it is: {rv}"
        )));
    }
    Ok(Value::Int(floor_mod(lv, rv)))
}

fn bitwise_and_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval_int(l, env, defs)?;
    let rv = eval_int(r, env, defs)?;
    Ok(Value::Int(lv & rv))
}

/// The pairs of the relation `relation`, with the pairs that `\o` of two of them
/// gives added until there are no more.
fn composed_pairs(relation: &BTreeSet<Value>) -> Result<BTreeSet<(Value, Value)>> {
    let mut pairs = BTreeSet::new();
    for element in relation {
        pairs.extend(infinite_sets::as_pair(element)?);
    }
    loop {
        let composed: BTreeSet<(Value, Value)> = pairs
            .iter()
            .flat_map(|(from, middle)| {
                pairs
                    .iter()
                    .filter(move |(other, _)| middle == other)
                    .map(move |(_, to)| (from.clone(), to.clone()))
            })
            .filter(|pair| !pairs.contains(pair))
            .collect();
        if composed.is_empty() {
            return Ok(pairs);
        }
        pairs.extend(composed);
    }
}

fn pair_value((from, to): (Value, Value)) -> Value {
    Value::tuple(vec![from, to])
}

fn transitive_closure_value(rel_expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let mut result = eval_set(rel_expr, env, defs)?;
    let pairs = composed_pairs(&result)?;
    result.extend(pairs.into_iter().map(pair_value));
    Ok(Value::set(result))
}

fn reflexive_transitive_closure_value(
    rel_expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let mut result = eval_set(rel_expr, env, defs)?;
    for (from, to) in composed_pairs(&result)? {
        result.insert(pair_value((from.clone(), from.clone())));
        result.insert(pair_value((to.clone(), to.clone())));
        result.insert(pair_value((from, to)));
    }
    Ok(Value::set(result))
}

fn exp_value(base: &Expr, exp: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let b = eval_int(base, env, defs)?;
    let e = eval_int(exp, env, defs)?;
    if e < 0 {
        return Err(EvalError::domain_error("negative exponent"));
    }
    let exponent = u32::try_from(e)
        .map_err(|_| EvalError::domain_error("integer overflow in exponentiation"))?;
    b.checked_pow(exponent)
        .map(Value::Int)
        .ok_or_else(|| EvalError::domain_error("integer overflow in exponentiation"))
}

fn neg_value(e: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let v = eval_int(e, env, defs)?;
    v.checked_neg()
        .map(Value::Int)
        .ok_or_else(|| EvalError::domain_error("integer overflow in negation"))
}

fn lt_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval_int(l, env, defs)?;
    let rv = eval_int(r, env, defs)?;
    Ok(Value::Bool(lv < rv))
}

fn le_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval_int(l, env, defs)?;
    let rv = eval_int(r, env, defs)?;
    Ok(Value::Bool(lv <= rv))
}

fn gt_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval_int(l, env, defs)?;
    let rv = eval_int(r, env, defs)?;
    Ok(Value::Bool(lv > rv))
}

fn ge_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval_int(l, env, defs)?;
    let rv = eval_int(r, env, defs)?;
    Ok(Value::Bool(lv >= rv))
}

fn set_enum_value(elems: &[Expr], env: &mut Env, defs: &Definitions) -> Result<Value> {
    let mut set = BTreeSet::new();
    for e in elems {
        set.insert(eval(e, env, defs)?);
    }
    Ok(Value::set(set))
}

fn set_range_value(lo: &Expr, hi: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let (low, high) = (eval_int(lo, env, defs)?, eval_int(hi, env, defs)?);
    let size = interval_size(low, high);
    if size > MAX_INTERVAL_SIZE {
        return Err(EvalError::domain_error(format!(
            "the set {low}..{high} has {size} elements, more than the {MAX_INTERVAL_SIZE} that \
             can be listed"
        )));
    }
    let set: BTreeSet<Value> = (low..=high).map(Value::Int).collect();
    Ok(Value::set(set))
}

/// The most elements of an interval that is listed, as many as the largest one of TLC's
/// integers from 1 has.
const MAX_INTERVAL_SIZE: i128 = i32::MAX as i128;

fn interval_size(low: i64, high: i64) -> i128 {
    (i128::from(high) - i128::from(low) + 1).max(0)
}

fn set_filter_value(
    var: &Arc<str>,
    domain: &Expr,
    predicate: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    if let Expr::Powerset(inner) = domain
        && let Some(sizes) = allowed_sizes(predicate, var, env, defs)
    {
        let base = eval(inner, env, defs)?;
        if is_infinite(&base) {
            if let Some(subsets) = at_most_the_empty_subset(sizes) {
                return Ok(Value::set(subsets));
            }
            let subsets = infinite_sets::subsets(base)?;
            return Ok(infinite_sets::filter(var, subsets, predicate, env, defs));
        }
        let elements: Vec<_> = infinite_sets::listed(base)?.into_iter().collect();
        return Ok(Value::set(subsets_of_sizes(&elements, sizes)));
    }

    let domain = eval(domain, env, defs)?;
    if let Expr::MatchesTuple(subject, pattern, unmatched, later) = predicate
        && matches!(subject.as_ref(), Expr::Var(name) if name == var)
    {
        if is_infinite(&domain) {
            return Ok(infinite_sets::filter(var, domain, predicate, env, defs));
        }
        return tuples_of_pattern(domain, pattern, *unmatched).or_else(|error| {
            nothing_bound(later, env, defs)
                .then(|| Value::set(BTreeSet::new()))
                .ok_or(error)
        });
    }
    if is_infinite(&domain) {
        return Ok(infinite_sets::filter(var, domain, predicate, env, defs));
    }
    let predicate = match (&domain, predicate) {
        (Value::Set(elements), Expr::And(test, condition)) => match test.as_ref() {
            Expr::MatchesTuple(subject, pattern, ..)
                if matches!(subject.as_ref(), Expr::Var(name) if name == var)
                    && set_facts::all_match(elements, pattern) =>
            {
                condition
            }
            _ => predicate,
        },
        _ => predicate,
    };
    let whole = match domain {
        Value::Set(elements) => elements,
        other => return Err(EvalError::type_mismatch("Set", other)),
    };
    let mut result = BTreeSet::new();
    let prev = env.remove(var);
    for val in whole.iter() {
        env.insert(var.clone(), val.clone());
        if eval_bool(predicate, env, defs)? {
            result.insert(val.clone());
        }
    }
    match prev {
        Some(old) => {
            env.insert(var.clone(), old);
        }
        None => {
            env.remove(var);
        }
    }
    Ok(set_facts::subset(&whole, result))
}

/// `domain`, the listed domain of a bound tuple of names, without its elements that
/// are not tuples of the shape `pattern`.
fn tuples_of_pattern(domain: Value, pattern: &TuplePattern, unmatched: Unmatched) -> Result<Value> {
    let Value::Set(elements) = domain else {
        return Err(EvalError::type_mismatch("Set", domain));
    };
    if set_facts::all_match(&elements, pattern) {
        return Ok(Value::Set(elements));
    }
    let matched = elements
        .iter()
        .map(|element| matches_tuple(element, pattern, unmatched))
        .collect::<Result<Vec<bool>>>()?;
    let tuples = elements
        .iter()
        .zip(matched)
        .filter(|(_, matched)| *matched)
        .map(|(element, _)| element.clone())
        .collect();
    Ok(set_facts::subset(&elements, tuples))
}

/// Whether one of the sets that the names after a bound tuple of names range over is
/// empty, so that the expression binds no names at all.
fn nothing_bound(later: &[Arc<Expr>], env: &mut Env, defs: &Definitions) -> bool {
    later
        .iter()
        .any(|set| eval(set, env, defs).is_ok_and(|set| infinite_sets::is_empty(&set)))
}

fn set_map_value(
    var: &Arc<str>,
    domain: &Expr,
    body: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let domain = eval(domain, env, defs)?;
    if is_infinite(&domain) {
        return Ok(infinite_sets::image(var, domain, body, env, defs));
    }
    let domain_vals = infinite_sets::listed(domain)?;
    let mut result = BTreeSet::new();
    let prev = env.remove(var);
    for val in domain_vals {
        env.insert(var.clone(), val);
        result.insert(eval(body, env, defs)?);
    }
    match prev {
        Some(old) => {
            env.insert(var.clone(), old);
        }
        None => {
            env.remove(var);
        }
    }
    Ok(Value::set(result))
}

fn union_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let left = eval(l, env, defs)?;
    let right = eval(r, env, defs)?;
    infinite_sets::union(left, right)
}

/// `l \cap r`. When one side decides membership from its expression (`SUBSET S`,
/// `[D -> R]`, `Seq(S)`) and the other is listed, the listed one is tested for
/// membership and the first is not built.
fn intersect_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let sides = match (is_structural_set_expr(l), is_structural_set_expr(r)) {
        (false, true) => Some((l, r)),
        (true, false) => Some((r, l)),
        _ => None,
    };
    let Some((source, set)) = sides else {
        let left = eval(l, env, defs)?;
        let right = eval(r, env, defs)?;
        return infinite_sets::intersection(left, right);
    };
    match eval(source, env, defs)? {
        Value::Set(elements) => filter_by_membership(elements, set, true, env, defs),
        source => infinite_sets::intersection(source, eval(set, env, defs)?),
    }
}

/// `l \ r`, with the elements of `l` tested for membership in `r` when `r` decides
/// it from its expression.
fn set_minus_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let left = eval(l, env, defs)?;
    match left {
        Value::Set(elements) if is_structural_set_expr(r) => {
            filter_by_membership(elements, r, false, env, defs)
        }
        left => infinite_sets::difference(left, eval(r, env, defs)?),
    }
}

/// The `elements` whose membership in `set` is `kept`.
fn filter_by_membership(
    elements: Arc<BTreeSet<Value>>,
    set: &Expr,
    kept: bool,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let mut result = BTreeSet::new();
    for element in elements.iter() {
        if in_set_symbolic(element, set, env, defs)? == kept {
            result.insert(element.clone());
        }
    }
    Ok(set_facts::subset(&elements, result))
}

fn cartesian_value(operands: &[Expr], env: &mut Env, defs: &Definitions) -> Result<Value> {
    let sets = operands
        .iter()
        .map(|operand| eval(operand, env, defs))
        .collect::<Result<Vec<_>>>()?;
    infinite_sets::product(sets)
}

fn subset_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let ls = match eval(l, env, defs)? {
        Value::Set(ls) => ls,
        left if is_infinite(&left) => {
            let right = eval(r, env, defs)?;
            return included(&left, &right);
        }
        other => return Err(EvalError::type_mismatch("Set", other)),
    };
    if !is_symbolic_set_expr(r, env, defs) {
        return included(&Value::Set(ls), &eval(r, env, defs)?);
    }
    lenient_membership(|| {
        let set = TestedSet::new(r, env, defs)?;
        every_part_contained(ls.iter().map(|member| set.contains(member, env, defs)))
    })
    .map(Value::Bool)
}

/// `left \subseteq right` as the operator evaluates it in the current mode.
fn included(left: &Value, right: &Value) -> Result<Value> {
    lenient_membership(|| infinite_sets::is_subset(left, right)).map(Value::Bool)
}

fn powerset_value(e: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    infinite_sets::subsets(eval(e, env, defs)?)
}

fn cardinality_value(e: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    if let Expr::SetRange(lo, hi) = e {
        let (low, high) = (eval_int(lo, env, defs)?, eval_int(hi, env, defs)?);
        return i64::try_from(interval_size(low, high))
            .map(Value::Int)
            .map_err(|_| {
                EvalError::domain_error(format!(
                    "the number of elements of {low}..{high} is not a 64-bit integer"
                ))
            });
    }
    infinite_sets::cardinality(&eval(e, env, defs)?)
}

fn is_finite_set_value(e: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    Ok(Value::Bool(infinite_sets::is_finite(&eval(e, env, defs)?)?))
}

/// `UNION e`. The sets of `UNION {A, B}` and `UNION {e : x \in S}` are united as
/// they are evaluated, without a set of them, whose order would compare them.
fn big_union_value(e: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let sets = match e {
        Expr::SetEnum(sets) => sets
            .iter()
            .map(|set| eval(set, env, defs))
            .collect::<Result<Vec<_>>>()?,
        Expr::SetMap(var, domain, set) => match eval(domain, env, defs)? {
            Value::Set(elements) => {
                with_each_element(var, &elements, env, |env| eval(set, env, defs))?
            }
            domain if is_infinite(&domain) => {
                let sets = infinite_sets::image(var, domain, set, env, defs);
                return Ok(LazySet::UnionOf(sets).into_value());
            }
            other => return Err(EvalError::type_mismatch("Set", other)),
        },
        _ => match eval(e, env, defs)? {
            sets if is_infinite(&sets) => return Ok(LazySet::UnionOf(sets).into_value()),
            sets => infinite_sets::listed(sets)?.into_iter().collect(),
        },
    };
    infinite_sets::union_of(sets)
}

/// What `evaluate` gives with `var` bound to each of `elements` in turn.
pub(super) fn with_each_element(
    var: &Arc<str>,
    elements: &BTreeSet<Value>,
    env: &mut Env,
    mut evaluate: impl FnMut(&mut Env) -> Result<Value>,
) -> Result<Vec<Value>> {
    let prev = env.remove(var);
    let values = elements
        .iter()
        .map(|element| {
            env.insert(var.clone(), element.clone());
            evaluate(env)
        })
        .collect();
    match prev {
        Some(old) => {
            env.insert(var.clone(), old);
        }
        None => {
            env.remove(var);
        }
    }
    values
}

fn exists_value(
    var: &Arc<str>,
    domain: &Expr,
    body: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let dom = eval_elements(domain, env, defs)?;
    let prev = env.remove(var);
    let mut found = false;
    for val in dom {
        env.insert(var.clone(), val);
        let b = eval_bool(body, env, defs)?;
        if b {
            found = true;
            break;
        }
    }
    match prev {
        Some(old) => {
            env.insert(var.clone(), old);
        }
        None => {
            env.remove(var);
        }
    }
    Ok(Value::Bool(found))
}

fn forall_value(
    var: &Arc<str>,
    domain: &Expr,
    body: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let dom = eval_elements(domain, env, defs)?;
    let prev = env.remove(var);
    let mut holds = true;
    for val in dom {
        env.insert(var.clone(), val);
        if !eval_bool(body, env, defs)? {
            holds = false;
            break;
        }
    }
    match prev {
        Some(old) => {
            env.insert(var.clone(), old);
        }
        None => {
            env.remove(var);
        }
    }
    Ok(Value::Bool(holds))
}

fn choose_value(
    var: &Arc<str>,
    domain: &Expr,
    body: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let dom = eval_elements(domain, env, defs)?;
    let prev = env.remove(var);
    let mut chosen = None;
    for val in &dom {
        env.insert(var.clone(), val.clone());
        if eval_bool(body, env, defs)? {
            chosen = Some(val.clone());
            break;
        }
    }
    match prev {
        Some(old) => {
            env.insert(var.clone(), old);
        }
        None => {
            env.remove(var);
        }
    }
    if let Some(v) = chosen {
        return Ok(v);
    }
    Err(EvalError::empty_choose())
}

fn fn_app_value(f: &Expr, arg: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    if let Expr::Lambda(params, body) = f {
        if params.len() != 1 {
            return Err(EvalError::domain_error(format!(
                "lambda expects {} args for [], got 1",
                params.len()
            )));
        }
        let av = eval(arg, env, defs)?;
        let prev = env.insert(params[0].clone(), av);
        let result = eval(body, env, defs);
        match prev {
            Some(old) => {
                env.insert(params[0].clone(), old);
            }
            None => {
                env.remove(&params[0]);
            }
        }
        return result;
    }
    if let Some(result) = apply_function_definition_at(f, Argument::Expr(arg), env, defs) {
        return result;
    }
    if let Expr::Var(name) = f
        && env.contains_key(name)
    {
        let av = eval(arg, env, defs)?;
        if let Some(function) = env.get(name) {
            return apply_fn_value(function, av);
        }
    }
    let fval = eval(f, env, defs)?;
    let av = eval(arg, env, defs)?;
    apply_fn_value(&fval, av)
}

fn fn_def_value(
    param: &Arc<str>,
    domain: &Expr,
    body: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let definition = FunctionDefinition {
        param,
        domain,
        body,
    };
    function_value(None, &definition, env, defs)
}

fn fn_call_value(
    name: &Arc<str>,
    args: &[Expr],
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let is_native = || !defs.contains_key(name);
    match name.as_ref() {
        "BitAnd" if is_native() => {
            if args.len() != 2 {
                return Err(EvalError::domain_error(format!(
                    "BitAnd expects 2 args, got {}",
                    args.len()
                )));
            }
            let a = eval_int(&args[0], env, defs)?;
            let b = eval_int(&args[1], env, defs)?;
            return Ok(Value::Int(a & b));
        }
        "BitOr" if is_native() => {
            if args.len() != 2 {
                return Err(EvalError::domain_error(format!(
                    "BitOr expects 2 args, got {}",
                    args.len()
                )));
            }
            let a = eval_int(&args[0], env, defs)?;
            let b = eval_int(&args[1], env, defs)?;
            return Ok(Value::Int(a | b));
        }
        "BitXor" if is_native() => {
            if args.len() != 2 {
                return Err(EvalError::domain_error(format!(
                    "BitXor expects 2 args, got {}",
                    args.len()
                )));
            }
            let a = eval_int(&args[0], env, defs)?;
            let b = eval_int(&args[1], env, defs)?;
            return Ok(Value::Int(a ^ b));
        }
        "BitNot" if is_native() => {
            if args.len() != 1 {
                return Err(EvalError::domain_error(format!(
                    "BitNot expects 1 arg, got {}",
                    args.len()
                )));
            }
            let a = eval_int(&args[0], env, defs)?;
            return Ok(Value::Int(!a));
        }
        "ShiftLeft" | "LeftShift" if is_native() => {
            if args.len() != 2 {
                return Err(EvalError::domain_error(format!(
                    "{} expects 2 args, got {}",
                    name,
                    args.len()
                )));
            }
            let a = eval_int(&args[0], env, defs)?;
            let b = eval_int(&args[1], env, defs)?;
            if !(0..=63).contains(&b) {
                return Err(EvalError::domain_error(format!(
                    "shift amount {} out of range (0-63)",
                    b
                )));
            }
            return Ok(Value::Int(a << b));
        }
        "ShiftRight" | "RightShift" if is_native() => {
            if args.len() != 2 {
                return Err(EvalError::domain_error(format!(
                    "{} expects 2 args, got {}",
                    name,
                    args.len()
                )));
            }
            let a = eval_int(&args[0], env, defs)?;
            let b = eval_int(&args[1], env, defs)?;
            if !(0..=63).contains(&b) {
                return Err(EvalError::domain_error(format!(
                    "shift amount {} out of range (0-63)",
                    b
                )));
            }
            return Ok(Value::Int(a >> b));
        }
        _ => {}
    }
    if let Some((params, body)) = defs.get(name) {
        if args.len() != params.len() {
            return Err(EvalError::domain_error(format!(
                "function {} expects {} args, got {}",
                crate::ast::written_name(name),
                params.len(),
                args.len()
            )));
        }
        if args
            .iter()
            .any(|arg| super::ast_utils::is_operator_reference(arg, env, defs))
            || super::ast_utils::operator_primes_parameter(params, body, defs)
            || primed_argument_read_by_enabled(params, args, body, defs)
        {
            return eval_substituted(body, params, args, env, defs);
        }
        if args.iter().any(|arg| super::once::is_awaited(arg, env))
            && !(params.iter()).any(|param| crate::substitution::is_read_by_instance(param, body))
        {
            return eval_awaited(body, params, args, env, defs);
        }
        eval_call(body, params, args, env, defs, defs, false)
    } else {
        Err(EvalError::undefined_var_with_env(name.clone(), env, defs))
    }
}

/// The value of a call with an argument that uses one without a value yet
/// ([`super::once::is_awaited`]): `body` gets it as it is written, evaluated once if it is used at
/// all, and the values of the others.
fn eval_awaited(
    body: &Expr,
    params: &[Arc<str>],
    args: &[Expr],
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let args = std::borrow::Cow::Borrowed(args);
    let (args, _places) = super::once::evaluated_once(params, body, args, env, (defs, defs));
    let (awaited, others): (Vec<_>, Vec<_>) = params
        .iter()
        .cloned()
        .zip(args.iter().cloned())
        .partition(|(_, arg)| super::once::is_awaited(arg, env));
    let body = Arc::new(crate::substitution::substitute_expr(body, &awaited));
    let (params, args): (Vec<_>, Vec<_>) = others.into_iter().unzip();
    eval_call(&body, &params, &args, env, defs, defs, false)
}

fn fn_merge_value(left: &Expr, right: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval(left, env, defs)?;
    let rv = eval(right, env, defs)?;
    match (function_map(&lv)?, function_map(&rv)?) {
        (Some(mut lf), Some(rf)) => {
            domains_are_comparable(&lf, &rf)?;
            for (k, v) in rf {
                lf.entry(k).or_insert(v);
            }
            Ok(Value::func(lf))
        }
        _ => Err(EvalError::TypeMismatch {
            expected: "Fn @@ Fn",
            got: Value::tuple(vec![lv, rv]),
            context: Some("function merge"),
            span: None,
        }),
    }
}

fn single_fn_value(key: &Expr, val: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let k = eval(key, env, defs)?;
    let v = eval(val, env, defs)?;
    let mut f = BTreeMap::new();
    f.insert(k, v);
    Ok(Value::func(f))
}

fn custom_op_value(
    name: &Arc<str>,
    left: &Expr,
    right: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    if let Some((params, body)) = defs.get(name) {
        if params.len() != 2 {
            return Err(EvalError::domain_error(format!(
                "infix operator {} is defined with {} parameters, expected 2",
                crate::ast::operator_display(name),
                params.len()
            )));
        }
        if super::ast_utils::operator_primes_parameter(params, body, defs) {
            let args = [(*left).clone(), (*right).clone()];
            return eval_substituted(body, params, &args, env, defs);
        }
        eval_call(body, params, &[left, right], env, defs, defs, false)
    } else {
        Err(EvalError::domain_error(format!(
            "undefined custom operator: {}",
            crate::ast::operator_display(name)
        )))
    }
}

fn except_value(
    f: &Expr,
    updates: &[(Vec<Expr>, Expr)],
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let mut result = eval(f, env, defs)?;
    if !result.is_function() {
        return Err(EvalError::domain_error(
            "EXCEPT requires a record, function or sequence",
        ));
    }
    for (keys, val) in updates {
        let mut key_vals = Vec::new();
        for k in keys {
            key_vals.push(eval(k, env, defs)?);
        }
        let mut new_value = |old: Value| {
            let at_key: Arc<str> = OLD_VALUE.into();
            let prev_at = env.insert(at_key.clone(), old);
            let new = eval(val, env, defs);
            match prev_at {
                Some(old) => env.insert(at_key, old),
                None => env.remove(&at_key),
            };
            new
        };
        if let Some(updated) = updated_at(&result, &key_vals, &mut new_value)? {
            result = updated;
        }
    }
    Ok(result)
}

fn old_value_value(env: &mut Env) -> Result<Value> {
    let at_key: Arc<str> = OLD_VALUE.into();
    env.get(&at_key)
        .cloned()
        .ok_or(EvalError::domain_error("@ used outside EXCEPT".to_string()))
}

/// `DOMAIN f`: of a function constructor or definition, the set after its `\in`,
/// without evaluating the values, whose errors do not change the domain.
fn domain_value(f: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    with_written_domain(f, env, defs, |domain, env| eval(domain, env, defs))
        .unwrap_or_else(|| domain_of_value(eval(f, env, defs)?))
}

thread_local! {
    /// The domains of function definitions that [`with_written_domain`] is using.
    static DOMAINS_IN_USE: RefCell<Vec<*const Expr>> = const { RefCell::new(Vec::new()) };
}

/// Ends the use of the last domain in [`DOMAINS_IN_USE`] when dropped.
struct DomainInUse;

impl Drop for DomainInUse {
    fn drop(&mut self) {
        DOMAINS_IN_USE.with(|domains| domains.borrow_mut().pop());
    }
}

/// `apply` to the [`written_domain`] of `f`; `None` when `f` has none, or when that
/// domain is in use already, because it depends on itself, as in
/// `f == [n \in DOMAIN f |-> 0]`. The function is then to be built, which ends in an
/// error. `apply` evaluates nothing but the domain: a filter over it may read `DOMAIN f`
/// in its predicate.
pub(crate) fn with_written_domain<'a, T>(
    f: &'a Expr,
    env: &mut Env,
    defs: &'a Definitions,
    apply: impl FnOnce(&'a Expr, &mut Env) -> Result<T>,
) -> Option<Result<T>> {
    let (name, domain) = written_domain(f, env, defs)?;
    if name.is_none() {
        return Some(apply(domain, env));
    }
    let entered = DOMAINS_IN_USE.with(|domains| {
        let mut domains = domains.borrow_mut();
        let is_new = !domains.contains(&std::ptr::from_ref(domain));
        if is_new {
            domains.push(domain);
        }
        is_new
    });
    if !entered {
        return None;
    }
    let in_use = DomainInUse;
    let result = apply(domain, env);
    drop(in_use);
    Some(result)
}

/// The domain of `f` as it is written, when `f` is a function constructor or the name
/// of a function definition, with that name.
pub(crate) fn written_domain<'a>(
    f: &'a Expr,
    env: &Env,
    defs: &'a Definitions,
) -> Option<(Option<&'a Arc<str>>, &'a Expr)> {
    match f {
        Expr::FnDef(_, domain, _) => Some((None, domain)),
        Expr::RandomConstant(..) => super::random_constants::written_domain(f, defs)
            .map(|(name, domain)| (Some(name), domain)),
        Expr::Var(name) if !env.contains_key(name) => match function_definition(name, defs) {
            Some(definition) => Some((Some(name), definition.domain)),
            None => written_domain(random_function(name, defs)?, env, defs),
        },
        _ => None,
    }
}

/// The domain of the function, sequence or record `fv`.
fn domain_of_value(fv: Value) -> Result<Value> {
    match fv {
        Value::Fn(fmap) => {
            let dom: BTreeSet<Value> = fmap.keys().cloned().collect();
            Ok(Value::set(dom))
        }
        Value::Tuple(seq) => {
            let dom: BTreeSet<Value> = (1..=seq.len()).map(|i| Value::Int(i as i64)).collect();
            Ok(Value::set(dom))
        }
        Value::Record(rec) => {
            let dom: BTreeSet<Value> = rec.keys().map(|f| Value::Str(f.clone())).collect();
            Ok(Value::set(dom))
        }
        Value::LazyFn(function) => Ok(function.domain.clone()),
        other => Err(EvalError::type_mismatch_ctx(
            "Fn, Sequence or Record",
            other,
            "DOMAIN",
        )),
    }
}

fn function_set_value(
    domain: &Expr,
    codomain: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let domain = eval(domain, env, defs)?;
    let codomain = eval(codomain, env, defs)?;
    infinite_sets::functions(domain, codomain)
}

fn record_lit_value(
    fields: &[(Arc<str>, Expr)],
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let mut rec = BTreeMap::new();
    for (name, expr) in fields {
        rec.insert(name.clone(), eval(expr, env, defs)?);
    }
    Ok(Value::record(rec))
}

fn record_set_value(
    fields: &[(Arc<str>, Expr)],
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let sets = fields
        .iter()
        .map(|(name, set)| Ok((name.clone(), eval(set, env, defs)?)))
        .collect::<Result<Vec<_>>>()?;
    infinite_sets::records(sets)
}

fn record_access_value(
    rec: &Expr,
    field: &Arc<str>,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let record = eval(rec, env, defs)?;
    if let Value::LazyFn(_) = record {
        return apply_fn_value(&record, Value::Str(field.clone()));
    }
    as_record(record)?
        .get(field)
        .cloned()
        .ok_or_else(|| EvalError::domain_error(format!("field '{}' not in record", field)))
}

fn tuple_lit_value(elems: &[Expr], env: &mut Env, defs: &Definitions) -> Result<Value> {
    let mut tup = Vec::new();
    for e in elems {
        tup.push(eval(e, env, defs)?);
    }
    Ok(Value::tuple(tup))
}

fn tuple_access_value(tup: &Expr, idx: usize, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let position = Argument::Value(Value::Int((idx + 1) as i64));
    if let Some(result) = apply_function_definition_at(tup, position, env, defs) {
        return result;
    }
    let v = eval(tup, env, defs)?;
    match v {
        Value::LazyFn(_) => apply_fn_value(&v, Value::Int((idx + 1) as i64)),
        Value::Tuple(tv) => tv.get(idx).cloned().ok_or_else(|| {
            EvalError::domain_error(format!(
                "sequence index {} out of bounds (sequence has {} elements)",
                idx + 1,
                tv.len()
            ))
        }),
        Value::Fn(fv) => {
            let key = Value::Int((idx + 1) as i64);
            fv.get(&key).cloned().ok_or_else(|| {
                EvalError::domain_error(format!("key {} not in function domain", idx + 1))
            })
        }
        other => Err(EvalError::TypeMismatch {
            expected: "Tuple or Fn",
            got: other,
            context: Some("tuple access"),
            span: None,
        }),
    }
}

fn head_value(seq: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let tv = eval_tuple(seq, env, defs)?;
    tv.first()
        .cloned()
        .ok_or_else(|| EvalError::domain_error("Head of empty sequence"))
}

fn tail_value(seq: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let sequence = Sequence::from_value(eval(seq, env, defs)?)?;
    match sequence.len() {
        0 => Err(EvalError::domain_error("Tail of empty sequence")),
        len => Ok(sequence.slice(1..len)),
    }
}

fn append_value(seq: &Expr, elem: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let mut tv = eval_tuple(seq, env, defs)?;
    let ev = eval(elem, env, defs)?;
    tv.push(ev);
    Ok(Value::tuple(tv))
}

fn concat_value(seq1: &Expr, seq2: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let first = Sequence::from_value(eval(seq1, env, defs)?)?;
    let second = Sequence::from_value(eval(seq2, env, defs)?)?;
    match (first, second) {
        (Sequence::Str(a), Sequence::Str(b)) => Ok(Value::Str(Arc::from(format!("{a}{b}")))),
        (Sequence::Tuple(a), Sequence::Tuple(b)) => {
            Ok(Value::tuple([a.as_slice(), b.as_slice()].concat()))
        }
        (Sequence::Str(_), Sequence::Tuple(b)) => Err(EvalError::TypeMismatch {
            expected: "Str",
            got: Value::Tuple(b),
            context: Some("\\o with a string operand"),
            span: None,
        }),
        (Sequence::Tuple(_), Sequence::Str(b)) => Err(EvalError::TypeMismatch {
            expected: "Tuple",
            got: Value::Str(b),
            context: Some("\\o with a sequence operand"),
            span: None,
        }),
    }
}

fn sub_seq_value(
    seq: &Expr,
    start: &Expr,
    end: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let sequence = Sequence::from_value(eval(seq, env, defs)?)?;
    let first = eval_int(start, env, defs)?;
    let last = eval_int(end, env, defs)?;
    Ok(sequence.slice(subseq_range(first, last, sequence.len())?))
}

fn select_seq_value(seq: &Expr, test: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let arity = match test {
        Expr::Lambda(params, _) => Some(params.len()),
        Expr::Var(name) => defs.get(name).map(|(params, _)| params.len()),
        _ => None,
    };
    if let Some(arity) = arity.filter(|&arity| arity != 1) {
        return Err(EvalError::domain_error(format!(
            "SelectSeq test expects 1 parameter, got {arity}"
        )));
    }
    let tv = eval_tuple(seq, env, defs)?;
    let mut result = Vec::new();
    for elem in tv {
        let keep = if let Expr::Lambda(params, body) = test {
            let prev = env.insert(params[0].clone(), elem.clone());
            let b = eval_bool(body, env, defs)?;
            match prev {
                Some(old) => {
                    env.insert(params[0].clone(), old);
                }
                None => {
                    env.remove(&params[0]);
                }
            }
            b
        } else {
            let call = operator_call(test, vec![Expr::Lit(elem.clone())]).ok_or_else(|| {
                EvalError::domain_error(
                    "SelectSeq test must be an operator name or a LAMBDA expression",
                )
            })?;
            eval_bool(&call, env, defs)?
        };
        if keep {
            result.push(elem);
        }
    }
    Ok(Value::tuple(result))
}

fn print_value(val: &Expr, result: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    note_effect();
    let v = eval(val, env, defs)?;
    if !effects_silenced() {
        eprintln!("[Print] {}", format_value(&v));
    }
    eval(result, env, defs)
}

fn assert_value(cond: &Expr, msg: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let c = eval_bool(cond, env, defs)?;
    if c {
        Ok(Value::Bool(true))
    } else {
        let m = eval(msg, env, defs)?;
        Err(EvalError::AssertionFailed {
            message: format_value(&m),
            span: None,
        })
    }
}

fn system_time_value() -> Result<Value> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        use std::time::{SystemTime, UNIX_EPOCH};
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_millis() as i64)
            .unwrap_or(0);
        Ok(Value::Int(now))
    }
    #[cfg(target_arch = "wasm32")]
    {
        Ok(Value::Int(0))
    }
}

fn permutations_value(set_expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let set = eval_set(set_expr, env, defs)?;
    let elements: Vec<Value> = set.into_iter().collect();
    let n = elements.len();
    let max = crate::eval::enum_caps().permutations;
    if n > max {
        return Err(EvalError::domain_error(format!(
            "Permutations of set with {} elements is too large (max {})",
            n, max
        )));
    }
    let is_sequence_domain = elements
        .iter()
        .zip(1i64..)
        .all(|(element, index)| *element == Value::Int(index));
    let is_record_domain = elements.iter().all(|e| matches!(e, Value::Str(_)));
    let result: BTreeSet<Value> = permutations(&elements)
        .into_iter()
        .map(|images| match (is_sequence_domain, is_record_domain) {
            (true, _) => Value::tuple(images),
            (false, true) => Value::func(elements.iter().cloned().zip(images).collect()),
            (false, false) => Value::Fn(Arc::new(elements.iter().cloned().zip(images).collect())),
        })
        .collect();
    Ok(Value::set(result))
}

fn sort_seq_value(
    seq_expr: &Expr,
    cmp_expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    match cmp_expr {
        Expr::Lambda(params, _) if params.len() != 2 => {
            return Err(EvalError::domain_error(
                "SortSeq comparator must take exactly 2 arguments",
            ));
        }
        Expr::Lambda(..) => {}
        Expr::Var(name) if defs.get(name).is_some_and(|(params, _)| params.len() != 2) => {
            return Err(EvalError::domain_error(
                "SortSeq comparator must take exactly 2 arguments",
            ));
        }
        other if operator_call(other, Vec::new()).is_none() => {
            return Err(EvalError::domain_error(
                "SortSeq comparator must be an operator name or a LAMBDA expression",
            ));
        }
        _ => {}
    }
    let elements = eval_tuple(seq_expr, env, defs)?;
    let mut local = env.clone();
    let mut precedes = |a: &Value, b: &Value| -> Result<bool> {
        match cmp_expr {
            Expr::Lambda(params, body) => {
                local.insert(params[0].clone(), a.clone());
                local.insert(params[1].clone(), b.clone());
                eval_bool(body, &mut local, defs)
            }
            _ => match operator_call(cmp_expr, vec![Expr::Lit(a.clone()), Expr::Lit(b.clone())]) {
                Some(call) => eval_bool(&call, &mut local, defs),
                None => Err(EvalError::domain_error(
                    "SortSeq comparator must be an operator name or a LAMBDA expression",
                )),
            },
        }
    };
    Ok(Value::tuple(insertion_sort(elements, &mut precedes)?))
}

fn print_t_value(val: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    note_effect();
    let v = eval(val, env, defs)?;
    if !effects_silenced() {
        eprintln!("[Print] {}", format_value(&v));
    }
    Ok(Value::Bool(true))
}

fn t_l_c_to_string_value(val: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let v = eval(val, env, defs)?;
    Ok(Value::Str(format_value(&v).into()))
}

fn random_element_value(set_expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let set = eval_set(set_expr, env, defs)?;
    if set.is_empty() {
        return Err(EvalError::domain_error("RandomElement of empty set"));
    }
    let elements: Vec<_> = set.into_iter().collect();
    let idx = super::random_constants::choice(elements.len()).unwrap_or_else(|| {
        note_effect();
        RNG.with(|rng| rng.borrow_mut().usize(..elements.len()))
    });
    elements
        .into_iter()
        .nth(idx)
        .ok_or_else(|| EvalError::domain_error("random element index out of bounds"))
}

fn t_l_c_get_value(idx_expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let key = eval(idx_expr, env, defs)?;
    match key {
        Value::Int(idx) => TLC_STATE.with(|state| {
            note_register_read();
            state.borrow().get(&key).cloned().ok_or_else(|| {
                EvalError::domain_error(format!(
                    "TLCGet({idx}): no value was set at index {idx} with TLCSet"
                ))
            })
        }),
        Value::Str(ref name) if is_named_register(name) => {
            TLC_STATE.with(|state| {
                note_register_read();
                state.borrow().get(&key).cloned().ok_or_else(|| {
                    EvalError::domain_error(format!("TLCGet({name}) was undefined."))
                })
            })
        }
        Value::Str(s) if s.as_ref() == "config" => Ok(tlc_config_record()),
        Value::Str(s) => CHECKER_STATS.with(|stats| {
            note_stats_read();
            let stats = stats.borrow();
            match s.as_ref() {
                "stats" => Ok(tlc_stats_record(&stats)),
                "distinct" => Ok(Value::Int(stats.distinct)),
                "level" => Ok(Value::Int(stats.level)),
                "diameter" => Ok(Value::Int(stats.diameter)),
                "queue" => Ok(Value::Int(stats.queue)),
                "duration" => Ok(Value::Int(stats.duration.seconds())),
                "generated" => Ok(Value::Int(stats.generated)),
                other => Err(EvalError::domain_error(format!(
                    "TLCGet: unknown key \"{}\"",
                    other
                ))),
            }
        }),
        other => Err(EvalError::TypeMismatch {
            expected: "Int or Str",
            got: other,
            context: Some("TLCGet key"),
            span: None,
        }),
    }
}

fn t_l_c_set_value(
    idx_expr: &Expr,
    val_expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    note_effect();
    let index = eval(idx_expr, env, defs)?;
    let val = eval(val_expr, env, defs)?;
    let register = match index {
        Value::Int(idx) if idx >= 0 => index,
        Value::Str(ref name) if is_named_register(name) => index,
        other => {
            return Err(EvalError::domain_error(format!(
                "The first argument of TLCSet should be a nonnegative integer, but instead it is: {}",
                crate::checker::format_value(&other)
            )));
        }
    };
    note_register_set();
    TLC_STATE.with(|state| {
        state.borrow_mut().insert(register, val);
    });
    Ok(Value::Bool(true))
}

fn community_value(
    operator: &CommunityOperator,
    args: &[Expr],
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let args = args
        .iter()
        .map(|arg| eval(arg, env, defs))
        .collect::<Result<Vec<_>>>()?;
    super::community::apply(*operator, &args)
}

fn if_value(
    cond: &Expr,
    then_br: &Expr,
    else_br: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    if eval_bool(cond, env, defs)? {
        eval(then_br, env, defs)
    } else {
        eval(else_br, env, defs)
    }
}

/// Whether nothing reads `name`, a value of a `LET` around `body`, in a spec where a `LET`
/// declares an instance: neither `body` nor an instance it uses. Its value can cost a call
/// of every operator around it, and TLC does not evaluate it either.
fn is_unread(name: &Arc<str>, value: &Expr, body: &Expr) -> bool {
    let is_call = |part: &Expr| {
        matches!(
            part,
            Expr::FnCall(..) | Expr::QualifiedCall(..) | Expr::CustomOp(..) | Expr::Let(..)
        )
    };
    crate::substitution::has_let_instance()
        && !matches!(value, Expr::Lit(_) | Expr::Var(_))
        && super::ast_utils::visit_subexpressions(value, &is_call)
        && !super::ast_utils::mentions(body, name)
        && !super::let_instance_reads(body, name)
}

fn let_value(
    var: &Arc<str>,
    binding: &Expr,
    body: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    if let Some(place) = super::once::place_of(var, binding) {
        return super::once::value_in(place, env, |env| eval(body, env, defs));
    }
    if let Some((params, op_body)) = super::ast_utils::parameterized_let_op(binding) {
        let mut local_defs = defs.clone();
        local_defs.insert(var.clone(), (params, Arc::new(op_body.clone())));
        return eval(body, env, &local_defs);
    }
    if let Expr::FnDef(..) = binding {
        let mut local_defs = defs.clone();
        local_defs.insert(var.clone(), (vec![], Arc::new((*binding).clone())));
        let prev = env.remove(var);
        let result = with_function(var, &local_defs, || eval(body, env, &local_defs));
        match prev {
            Some(old) => {
                env.insert(var.clone(), old);
            }
            None => {
                env.remove(var);
            }
        }
        result
    } else {
        if let Some(operator) =
            super::ast_utils::operator_read_by_instance(var, binding, body, env, defs)
        {
            return let_value(var, &operator, body, env, defs);
        }
        if super::ast_utils::is_operator_reference(binding, env, defs)
            || primed_binding_read_by_enabled(var, binding, body, defs)
            || super::ast_utils::let_reaches_primed(var, binding, body, defs)
            || super::once::is_awaited(binding, env)
        {
            return eval_let_substituted(var, binding, body, env, defs);
        }
        if is_unread(var, binding, body) {
            return eval(body, env, defs);
        }
        let val = match eval(binding, env, defs) {
            Ok(value) => value,
            Err(_) if super::ast_utils::contains_prime_ref(binding, defs) => {
                return eval_let_substituted(var, binding, body, env, defs);
            }
            Err(e) => match deferred_argument(&e, binding, env, defs) {
                Some(lazy) => {
                    let DeferredBody {
                        body,
                        defs: extended,
                        errors,
                        kept,
                    } = with_deferred_definitions(body, vec![(var.clone(), lazy)], env, defs);
                    let shadowed = kept
                        .first()
                        .and_then(|name| Some((name.clone(), env.remove(name)?)));
                    let result = super::global_state::with_deferred_errors(errors, || {
                        eval(&body, env, extended.as_ref().unwrap_or(defs))
                    });
                    if let Some((name, value)) = shadowed {
                        env.insert(name, value);
                    }
                    return result;
                }
                None => return Err(e),
            },
        };
        let prev = env.insert(var.clone(), val);
        let result = super::global_state::with_value_bound_name(var, || eval(body, env, defs));
        match prev {
            Some(old) => {
                env.insert(var.clone(), old);
            }
            None => {
                env.remove(var);
            }
        }
        result
    }
}

fn case_value(branches: &[(Expr, Expr)], env: &mut Env, defs: &Definitions) -> Result<Value> {
    for (cond, result) in branches {
        if eval_bool(cond, env, defs)? {
            return eval(result, env, defs);
        }
    }
    Err(EvalError::domain_error("no case matched"))
}

fn unchanged_value(vars: &[Arc<str>], env: &mut Env, defs: &Definitions) -> Result<Value> {
    for part in unchanged_parts(vars, defs) {
        let unchanged = match &part {
            UnchangedPart::Variable(var) => {
                let current = eval(&Expr::Var(var.clone()), env, defs)?;
                let primed = crate::intern::primed_name(var);
                let next = match env.get(&primed) {
                    Some(next) => next.clone(),
                    None if super::global_state::is_value_bound_name(var)
                        && !crate::ast::is_old_value_name(var) =>
                    {
                        return Err(EvalError::undefined_var_with_env(primed, env, defs));
                    }
                    None => eval(&Expr::Prime(var.clone()), env, defs)?,
                };
                current == next
            }
            UnchangedPart::Expression(_) => eval_bool(&part.equation(), env, defs)?,
        };
        if !unchanged {
            return Ok(Value::Bool(false));
        }
    }
    Ok(Value::Bool(true))
}

fn diamond_action_value(
    action: &Expr,
    subscript: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    eval(&angle_action_step(action, subscript), env, defs)
}

fn enabled_op_value(action: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let (vars, current) = EnabledState::of(enabled_state_vars()?, env).into_parts();
    action_enabled(action, &current, &vars, env, defs)
}

/// The state variables `ENABLED` reads, without the names of [`ArgumentVariables`], or an
/// error outside a check.
fn enabled_state_vars() -> Result<Vec<Arc<str>>> {
    let mut vars = super::global_state::state_vars_in_scope().ok_or_else(|| {
        EvalError::domain_error(
            "ENABLED can be evaluated only in an invariant, a PROPERTY, or a liveness \
             check, not while generating states",
        )
    })?;
    vars.retain(|var| !crate::substitution::is_named_as_variable(var));
    Ok(vars)
}

/// The state variables an `ENABLED` is about.
struct EnabledState {
    /// Those with a value, in the order of the values of `current`.
    vars: Vec<Arc<str>>,
    current: crate::ast::State,
    /// The others, which the action can assign but not read: a variable has no value in the next
    /// state of an action that says nothing about it, when a primed expression has the `ENABLED`.
    without_value: Vec<Arc<str>>,
}

impl EnabledState {
    fn of(state_vars: Vec<Arc<str>>, env: &Env) -> Self {
        let (vars, without_value): (Vec<_>, Vec<_>) = state_vars
            .into_iter()
            .partition(|var| env.get(var).is_some());
        let values = vars.iter().filter_map(|var| env.get(var).cloned());
        let current = crate::ast::State {
            values: values.collect(),
        };
        Self {
            vars,
            current,
            without_value,
        }
    }

    /// Gives `name` the value `value`.
    fn bind(&mut self, name: &Arc<str>, value: Value) {
        match self.vars.iter().position(|var| var == name) {
            Some(index) => self.current.values[index] = value,
            None => {
                self.without_value.retain(|var| var != name);
                self.vars.push(name.clone());
                self.current.values.push(value);
            }
        }
    }

    /// The state, and all the variables, first those with a value.
    fn into_parts(self) -> (Vec<Arc<str>>, crate::ast::State) {
        let vars = self.vars.into_iter().chain(self.without_value).collect();
        (vars, self.current)
    }
}

fn action_enabled(
    action: &Expr,
    current: &crate::ast::State,
    vars: &[Arc<str>],
    env: &Env,
    defs: &Definitions,
) -> Result<Value> {
    let enabled = match action {
        Expr::DiamondAction(action, subscript) => {
            super::state::is_angle_action_enabled(action, subscript, current, vars, env, defs)?
        }
        _ => super::state::is_action_enabled(action, current, vars, env, defs)?,
    };
    Ok(Value::Bool(enabled))
}

/// [`Expr::InstanceEnabled`]: `ENABLED` of `action` over the state variables in
/// scope and the instanced module's variables `bindings` names, each holding the
/// value of its expression in the current state. A module variable named like a
/// state variable is that variable, as `ENABLED` binds primed variables by name
/// in TLC: its prime in an argument is the module variable's.
fn instance_enabled_value(
    bindings: &[(Arc<str>, Expr)],
    action: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let mut state = EnabledState::of(enabled_state_vars()?, env);
    for (name, value) in bindings {
        let value = eval(value, env, defs)?;
        state.bind(name, value);
    }
    let (vars, current) = state.into_parts();
    super::global_state::with_state_vars(&vars, || {
        action_enabled(action, &current, &vars, env, defs)
    })
}

/// The argument of a function application: an expression to evaluate, or a
/// value already known, as the position `i` of `t[i]`.
enum Argument<'a> {
    Expr(&'a Expr),
    Value(Value),
}

impl Argument<'_> {
    fn value(self, env: &mut Env, defs: &Definitions) -> Result<Value> {
        match self {
            Argument::Expr(expr) => eval(expr, env, defs),
            Argument::Value(value) => Ok(value),
        }
    }
}

/// Whether the function `definition` is the same in every state: its domain and
/// body refer to no state variable, so its primed `f'` is `f` itself, even where
/// no next state is in scope, as for a constant in TLC.
fn is_rigid_function(definition: &FunctionDefinition, defs: &Definitions) -> bool {
    super::global_state::state_vars_in_scope().is_some_and(|vars| {
        !super::ast_utils::references_state(definition.domain, &vars, defs)
            && !super::ast_utils::references_state(definition.body, &vars, defs)
    })
}

/// The function definition an application `f[k]` applies, and where.
enum FunctionTarget<'a> {
    Random(&'a Expr),
    Current(Option<&'a Arc<str>>, FunctionDefinition<'a>),
    Next(&'a Arc<str>, FunctionDefinition<'a>),
    Instance(Arc<str>, Definitions),
}

/// The random constant that is a function and that `name` stands for in `defs`.
fn random_function<'a>(name: &Arc<str>, defs: &'a Definitions) -> Option<&'a Expr> {
    defs.get(name)
        .filter(|(params, _)| params.is_empty())
        .map(|(_, body)| body.as_ref())
        .filter(|body| super::random_constants::is_function(body, defs))
}

fn is_function(name: &Arc<str>, defs: &Definitions) -> bool {
    function_definition(name, defs).is_some() || random_function(name, defs).is_some()
}

fn apply_random(constant: &Expr, key: Value, env: &mut Env, defs: &Definitions) -> Result<Value> {
    match super::random_constants::applied(constant, key.clone(), env, defs) {
        Some(value) => value,
        None => apply_fn_value(&eval(constant, env, defs)?, key),
    }
}

/// `f[arg]` when `f` is a function definition, `f[x \in S] == e`, its primed
/// `f'`, an instance's `I!f`, or `[x \in S |-> e]`, applied without building
/// the whole function; `None` when `f` is a value to evaluate first.
fn apply_function_definition_at(
    f: &Expr,
    arg: Argument,
    env: &mut Env,
    defs: &Definitions,
) -> Option<Result<Value>> {
    let target = match f {
        Expr::RandomConstant(..) if super::random_constants::is_function(f, defs) => {
            FunctionTarget::Random(f)
        }
        Expr::RandomConstant(_, _, body) if super::uses_search_data(body, defs) => {
            FunctionTarget::Current(None, FunctionDefinition::of(body)?)
        }
        Expr::Var(name)
            if !env.contains_key(name)
                && let Some(constant) = random_function(name, defs) =>
        {
            FunctionTarget::Random(constant)
        }
        Expr::Var(name) if !env.contains_key(name) => {
            FunctionTarget::Current(Some(name), function_definition(name, defs)?)
        }
        Expr::Prime(name) => {
            let definition = function_definition(name, defs)?;
            if env.contains_key(&crate::intern::primed_name(name)) {
                return None;
            }
            match is_rigid_function(&definition, defs) {
                true => FunctionTarget::Current(Some(name), definition),
                false => FunctionTarget::Next(name, definition),
            }
        }
        Expr::FnDef(..) => FunctionTarget::Current(None, FunctionDefinition::of(f)?),
        Expr::QualifiedCall(instance, op, args) if args.is_empty() => {
            match instance_definitions(instance, op, env, defs)? {
                Ok((key, instance_defs)) => FunctionTarget::Instance(key, instance_defs),
                Err(error) => return Some(Err(error)),
            }
        }
        _ => return None,
    };
    let key = match arg.value(env, defs) {
        Ok(key) => key,
        Err(error) => return Some(Err(error)),
    };
    Some(match target {
        FunctionTarget::Random(constant) => apply_random(constant, key, env, defs),
        FunctionTarget::Current(name, definition) => {
            apply_function(name, &definition, key, env, defs)
        }
        FunctionTarget::Next(name, definition) => {
            in_next_state(&crate::ast::written_name(name), env, |env| {
                apply_function_anew(Some(name), &definition, key, env, defs)
            })
        }
        FunctionTarget::Instance(scoped, instance_defs) => {
            if let Some(constant) = random_function(&scoped, &instance_defs) {
                return Some(apply_random(constant, key, env, &instance_defs));
            }
            match function_definition(&scoped, &instance_defs) {
                Some(definition) => {
                    apply_function(Some(&scoped), &definition, key, env, &instance_defs)
                }
                None => eval(&Expr::Var(scoped), env, &instance_defs)
                    .and_then(|function| apply_fn_value(&function, key)),
            }
        }
    })
}

/// The key of `op` in the instance `I` or `P(args)` and `defs` with the
/// instance's definitions, as a qualified call `I!Op` evaluates `Op`, when `op`
/// is a function definition of the instance; `None` otherwise, leaving the call
/// to the qualified-call path.
fn instance_definitions(
    instance: &Expr,
    op: &Arc<str>,
    env: &mut Env,
    defs: &Definitions,
) -> Option<Result<(Arc<str>, Definitions)>> {
    let (alias, instance_defs) = match instance {
        Expr::Var(name) => RESOLVED_INSTANCES.with(|instances| {
            let instances = instances.borrow();
            let instance_defs = instances.get(name)?;
            is_function(op, instance_defs).then_some(())?;
            Some((name, instance_defs.clone()))
        })?,
        Expr::FnCall(name, args) => {
            let parameterized = PARAMETERIZED_INSTANCES.with(|instances| {
                let instances = instances.borrow();
                let parameterized = instances.get(name)?;
                let key = crate::ast::instance_key(name, op);
                is_function(&key, &parameterized.module_defs).then_some(())?;
                Some(parameterized.clone())
            })?;
            if parameterized.params.len() != args.len() {
                return None;
            }
            let vars = super::global_state::state_vars_in_scope();
            let inst_args = super::instance_arguments(args, env, defs, vars.as_deref());
            (
                name,
                super::resolve_parameterized_defs_symbolic(&parameterized, inst_args),
            )
        }
        _ => return None,
    };
    Some(Ok((
        crate::ast::instance_key(alias, op),
        super::with_instance_definitions(defs, alias, &instance_defs),
    )))
}
