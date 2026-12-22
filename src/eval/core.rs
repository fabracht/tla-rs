use super::Definitions;
use super::bounded_integers::{Enumerations, is_infinite, set_elements};
use super::combinatorics::{
    detect_cardinality_constraint, enumerate_subbags, generate_subsets_with_constraint,
    permutations,
};
use super::compare::{lenient_membership, mismatch_is_false, operands_equal, value_contains};
use super::error::{EvalError, Result};
#[cfg(feature = "profiling")]
use super::global_state::PROFILING_STATS;
use super::global_state::{
    CHECKER_STATS, PARAMETERIZED_INSTANCES, RESOLVED_INSTANCES, RNG, TLC_STATE, current_trace,
    effects_silenced, is_named_register, note_effect, note_register_read, note_stats_read,
    tlc_config_record, tlc_get_or_default,
};
use super::helpers::{
    Sequence, apply_fn_value, cartesian_product_records, eval_bool, eval_fn, eval_int, eval_record,
    eval_set, eval_tuple, fn_as_tuple, get_nested, in_set_symbolic, is_structural_set_expr,
    is_symbolic_set_expr, subseq_range, update_nested_value,
};
use super::infinite_sets::{
    eval_component, infinite_subset, size, truncated, truncated_equality, unbounded, undecided,
};
use super::recursive::{
    FunctionDefinition, apply_function, apply_function_anew, function_definition, function_value,
    function_value_anew, with_function,
};
use crate::ast::{CommunityOperator, Env, Expr, Quantifier, TlcExtOperator, Value};
use crate::checker::format_value;
use crate::integer_set::IntegerSet;
use crate::substitution::{angle_action_step, substitute_expr};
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
pub(super) fn operator_call(operator: &Expr, args: Vec<Expr>) -> Option<Expr> {
    match operator {
        Expr::Var(name) => Some(Expr::FnCall(name.clone(), args)),
        Expr::QualifiedCall(instance, name, instance_args) if instance_args.is_empty() => {
            Some(Expr::QualifiedCall(instance.clone(), name.clone(), args))
        }
        _ => None,
    }
}
pub fn eval(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || eval_inner(expr, env, defs))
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
        && super::ast_utils::contains_prime_syntactically(binding)
        && super::ast_utils::enabled_reads(body, name, defs)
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
/// primed variable without a value yet.
fn eval_substituted(
    body: &Expr,
    params: &[Arc<str>],
    args: &[Expr],
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let subs: Vec<(Arc<str>, Expr)> = params.iter().cloned().zip(args.iter().cloned()).collect();
    eval(&substitute_expr(body, &subs), env, defs)
}

/// `body` with `params` bound to `args`, evaluated with `arg_defs` in the caller's
/// environment. An argument that fails to evaluate is deferred
/// ([`deferred_argument`]), so its error is raised only where the body uses it, as
/// in TLC; the others are bound to their values, each evaluated once.
fn eval_call<A: std::borrow::Borrow<Expr>>(
    body: &Expr,
    params: &[Arc<str>],
    args: &[A],
    env: &mut Env,
    arg_defs: &Definitions,
    body_defs: &Definitions,
    in_instance: bool,
) -> Result<Value> {
    if let Expr::TLCExt(TlcExtOperator::Defer, _) = body {
        return Ok(Value::Bool(true));
    }
    let mut arg_vals = Vec::with_capacity(params.len());
    let mut deferred = Vec::new();
    for (param, arg) in params.iter().zip(args) {
        let arg_expr = arg.borrow();
        let before = Enumerations::so_far();
        match eval(arg_expr, env, arg_defs) {
            Ok(_) if before.added() && truncated(arg_expr, env, arg_defs)?.is_some() => {
                before.forget_added();
                let owned: Vec<Expr> = args.iter().map(|arg| arg.borrow().clone()).collect();
                return eval_substituted(body, params, &owned, env, body_defs);
            }
            Ok(value) => arg_vals.push((param.clone(), value)),
            Err(e) if super::ast_utils::contains_prime_ref(arg_expr, arg_defs) => {
                if in_instance {
                    return Err(e);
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
    let (body, body_defs, errors) = if deferred.is_empty() {
        (body, body_defs, Vec::new())
    } else {
        let DeferredBody { body, defs, errors } =
            with_deferred_definitions(body, deferred, env, body_defs);
        deferred_body = body;
        deferred_defs = defs;
        (
            &deferred_body,
            deferred_defs.as_ref().unwrap_or(body_defs),
            errors,
        )
    };
    let mut prevs = Vec::with_capacity(arg_vals.len());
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

/// A body whose deferred parameters are renamed to fresh names: `defs`, when a
/// new deferred expression needed it, extends the definitions with one
/// zero-parameter definition per such expression, and `errors` holds each
/// deferred error under its name, for [`super::global_state::with_deferred_errors`].
struct DeferredBody {
    body: Expr,
    defs: Option<Definitions>,
    errors: Vec<(Arc<str>, EvalError)>,
}

/// `body` with each deferred parameter renamed to a fresh name: a deferred
/// expression is shared by every use. A deferred expression that is already a
/// name (the previous level's definition, through recursion) is used as it is,
/// so `defs` is extended only for a new expression.
fn with_deferred_definitions(
    body: &Expr,
    deferred: Vec<(Arc<str>, Deferred)>,
    env: &Env,
    defs: &Definitions,
) -> DeferredBody {
    let mut extended: Option<Definitions> = None;
    let mut errors = Vec::new();
    let mut renames = Vec::with_capacity(deferred.len());
    for (param, deferral) in deferred {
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
/// primed argument is substituted as before ([`eval_call`]).
fn deferred_argument(
    error: &EvalError,
    expr: &Expr,
    env: &Env,
    defs: &Definitions,
) -> Option<Deferred> {
    let state_vars = super::global_state::state_vars_in_scope();
    let undefined_name = match error {
        EvalError::UndefinedVar { name, .. } => Some(
            !name.ends_with('\'') && !state_vars.as_ref().is_some_and(|vars| vars.contains(name)),
        ),
        _ => None,
    };
    if undefined_name == Some(true) {
        return None;
    }
    let closed = closed_over(expr, env);
    let calls_definition = |node: &Expr| match node {
        Expr::Var(name) | Expr::FnCall(name, _) => defs.contains_key(name) && !name.contains('$'),
        Expr::QualifiedCall(..) | Expr::CustomOp(..) => true,
        _ => false,
    };
    let must_evaluate_here = super::ast_utils::expr_contains(expr, &Expr::OldValue)
        || super::ast_utils::refers_through_definitions(&closed, defs, &calls_definition);
    match (must_evaluate_here, undefined_name) {
        (false, _) => Some(Deferred::Expression(closed)),
        (true, None) => Some(Deferred::Error(error.clone())),
        (true, Some(_)) => None,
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
/// names the environment holds a next-state value for.
fn in_next_state(
    name: &dyn std::fmt::Display,
    env: &mut Env,
    evaluate: impl FnOnce(&mut Env) -> Result<Value>,
) -> Result<Value> {
    let vars = super::global_state::state_vars_in_scope().unwrap_or_else(|| {
        env.keys()
            .filter_map(|key| key.strip_suffix('\'').map(crate::intern::intern))
            .filter(|base| env.contains_key(base))
            .collect()
    });
    let primed: Vec<Arc<str>> = vars.iter().map(|v| crate::intern::primed_name(v)).collect();
    if !primed.iter().any(|p| env.contains_key(p)) {
        return Err(EvalError::domain_error(format!(
            "cannot evaluate `{name}'`: no next-state values are in scope"
        )));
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
    let result = evaluate(env);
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
        } else {
            EvalError::domain_error(format!(
                "cannot evaluate `{name}'`: {} has no next-state value here ({error})",
                unassigned.join(", ")
            ))
        }
    })
}

/// Evaluates one node by handing it to the function for its kind. Each kind
/// has its own function so that the frame of this recursive function stays
/// small: an unoptimized build reserves a stack slot for every local of every
/// arm of a `match`, which made each nested evaluation take about 100 KiB of
/// stack when the arms were written inline.
fn eval_inner(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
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
            Err(EvalError::domain_error(format!(
                "attempted to evaluate the unbounded {quantifier} {var} : ..., which TLC does not \
                 evaluate: bound it ({quantifier} {var} \\in S : ...)"
            )))
        }
        Expr::Unbounded(quantifier, var) => Err(EvalError::domain_error(format!(
            "attempted to evaluate the temporal quantifier {quantifier} {var} : ..., which TLC \
             cannot handle"
        ))),

        Expr::ChooseUnbounded(var, _) => Err(EvalError::domain_error(format!(
            "attempted to evaluate the unbounded CHOOSE {var} : ..., which TLC does not evaluate: \
             bound it (CHOOSE {var} \\in S : ...) or override its definition with a model value in the cfg"
        ))),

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

        Expr::Len(seq) => Ok(Value::Int(
            Sequence::from_value(eval(seq, env, defs)?)?.len() as i64,
        )),

        Expr::Head(seq) => head_value(seq, env, defs),

        Expr::Tail(seq) => tail_value(seq, env, defs),

        Expr::Append(seq, elem) => append_value(seq, elem, env, defs),

        Expr::Concat(seq1, seq2) => concat_value(seq1, seq2, env, defs),

        Expr::SubSeq(seq, start, end) => sub_seq_value(seq, start, end, env, defs),

        Expr::SelectSeq(seq, test) => select_seq_value(seq, test, env, defs),

        Expr::SeqSet(_) => Err(EvalError::domain_error(
            "Seq(S) cannot be enumerated (infinite set); use for membership tests only",
        )),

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

        Expr::IsABag(bag_expr) => is_a_bag_value(bag_expr, env, defs),

        Expr::BagToSet(bag_expr) => bag_to_set_value(bag_expr, env, defs),

        Expr::SetToBag(set_expr) => set_to_bag_value(set_expr, env, defs),

        Expr::BagIn(elem_expr, bag_expr) => bag_in_value(elem_expr, bag_expr, env, defs),

        Expr::EmptyBag => Ok(Value::func(BTreeMap::new())),

        Expr::BagAdd(left, right) => bag_add_value(left, right, env, defs),

        Expr::BagSub(left, right) => bag_sub_value(left, right, env, defs),

        Expr::BagUnion(bags_expr) => bag_union_value(bags_expr, env, defs),

        Expr::SqSubseteq(left, right) => sq_subseteq_value(left, right, env, defs),

        Expr::SubBag(bag_expr) => sub_bag_value(bag_expr, env, defs),

        Expr::BagOfAll(expr, bag_expr) => bag_of_all_value(expr, bag_expr, env, defs),

        Expr::BagCardinality(bag_expr) => bag_cardinality_value(bag_expr, env, defs),

        Expr::CopiesIn(elem_expr, bag_expr) => copies_in_value(elem_expr, bag_expr, env, defs),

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
            Expr::Var(instance_name) => RESOLVED_INSTANCES.with(|inst_ref| {
                let instances = inst_ref.borrow();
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

                let merged_defs =
                    super::with_instance_definitions(defs, instance_name, instance_defs);

                if super::ast_utils::instance_call_passes_operator(args, env, defs)?
                    || super::ast_utils::operator_primes_parameter(params, body, &merged_defs)
                    || primed_argument_read_by_enabled(params, args, body, &merged_defs)
                {
                    return eval_substituted(body, params, args, env, &merged_defs);
                }
                if params.is_empty()
                    && let Some(definition) = FunctionDefinition::of(body)
                {
                    return function_value(Some(op), &definition, env, &merged_defs);
                }

                eval_call(body, params, args, env, defs, &merged_defs, true)
            }),
            Expr::FnCall(instance_name, instance_args) => {
                PARAMETERIZED_INSTANCES.with(|inst_ref| {
                    let instances = inst_ref.borrow();
                    let param_inst = instances.get(instance_name).ok_or_else(|| {
                        EvalError::missing_instance(instance_name, defs, "parameterized instance")
                    })?;

                    if instance_args.len() != param_inst.params.len() {
                        return Err(EvalError::domain_error(format!(
                            "parameterized instance {} expects {} args, got {}",
                            crate::ast::instance_display(instance_name),
                            param_inst.params.len(),
                            instance_args.len()
                        )));
                    }

                    let vars = super::global_state::state_vars_in_scope();
                    let inst_args =
                        super::instance_arguments(instance_args, env, defs, vars.as_deref());
                    let instance_defs =
                        super::resolve_parameterized_defs_symbolic(param_inst, inst_args);

                    let scoped = crate::ast::instance_key(instance_name, op);
                    let (params, body) = instance_defs.get(&scoped).ok_or_else(|| {
                        EvalError::domain_error(format!(
                            "operator {op} not found in instance {}",
                            crate::ast::instance_display(instance_name)
                        ))
                    })?;

                    if args.len() != params.len() {
                        return Err(EvalError::domain_error(format!(
                            "{}(...)!{} expects {} args, got {}",
                            crate::ast::instance_display(instance_name),
                            op,
                            params.len(),
                            args.len()
                        )));
                    }

                    let merged_defs =
                        super::with_instance_definitions(defs, instance_name, &instance_defs);

                    if super::ast_utils::instance_call_passes_operator(args, env, defs)?
                        || super::ast_utils::operator_primes_parameter(params, body, &merged_defs)
                        || primed_argument_read_by_enabled(params, args, body, &merged_defs)
                    {
                        return eval_substituted(body, params, args, env, &merged_defs);
                    }

                    eval_call(body, params, args, env, defs, &merged_defs, true)
                })
            }
            Expr::Unparsed(unparsed) => Err(EvalError::unparsed(unparsed)),
            _ => Err(EvalError::domain_error(format!(
                "qualified call requires instance name or parameterized instance call, got {:?}",
                instance_expr
            ))),
        },

        Expr::LabeledAction(_label, action) => eval(action, env, defs),
    }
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
            return in_next_state(name, env, |env| {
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
    let before = Enumerations::so_far();
    let lv = match (eval(l, env, defs), l) {
        (Ok(value), _) => value,
        (Err(error), Expr::Prime(_)) => {
            return Err(eval(r, env, defs).err().unwrap_or(error));
        }
        (Err(error), _) => return Err(error),
    };
    let rv = eval(r, env, defs)?;
    Ok(Value::Bool(sides_equal(
        (l, &lv),
        (r, &rv),
        before,
        env,
        defs,
    )?))
}

/// Whether two expressions, evaluated since `before` to `lv` and `rv`, are equal.
fn sides_equal(
    (l, lv): (&Expr, &Value),
    (r, rv): (&Expr, &Value),
    before: Enumerations,
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
    if before.added()
        && !mismatch_is_false()
        && let Some(equal) = truncated_equality((l, lv), (r, rv), env, defs)?
    {
        return Ok(equal);
    }
    operands_equal(lv, rv)
}

fn neq_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let before = Enumerations::so_far();
    let lv = eval(l, env, defs)?;
    let rv = eval(r, env, defs)?;
    Ok(Value::Bool(!sides_equal(
        (l, &lv),
        (r, &rv),
        before,
        env,
        defs,
    )?))
}

fn in_value(elem: &Expr, set: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    Ok(Value::Bool(expression_in(elem, set, env, defs)?))
}

fn not_in_value(elem: &Expr, set: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    Ok(Value::Bool(!expression_in(elem, set, env, defs)?))
}

fn expression_in(elem: &Expr, set: &Expr, env: &mut Env, defs: &Definitions) -> Result<bool> {
    let before = Enumerations::so_far();
    let ev = eval(elem, env, defs)?;
    if before.added()
        && matches!(ev, Value::Set(_))
        && let Some(name) = truncated(elem, env, defs)?
    {
        return match set {
            Expr::Powerset(whole) => infinite_subset(elem, whole, env, defs),
            _ => Err(undecided("a membership", &name)),
        };
    }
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

fn transitive_closure_value(rel_expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let rel = eval_set(rel_expr, env, defs)?;
    let mut result = rel.clone();
    let mut changed = true;
    while changed {
        changed = false;
        let pairs: Vec<_> = result.iter().cloned().collect();
        for p1 in &pairs {
            for p2 in &pairs {
                if let (Value::Tuple(t1), Value::Tuple(t2)) = (p1, p2)
                    && t1.len() == 2
                    && t2.len() == 2
                    && t1[1] == t2[0]
                {
                    let new_pair = Value::tuple(vec![t1[0].clone(), t2[1].clone()]);
                    if !result.contains(&new_pair) {
                        result.insert(new_pair);
                        changed = true;
                    }
                }
            }
        }
    }
    Ok(Value::set(result))
}

fn reflexive_transitive_closure_value(
    rel_expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let rel = eval_set(rel_expr, env, defs)?;
    let mut result = rel.clone();
    let mut changed = true;
    while changed {
        changed = false;
        let pairs: Vec<_> = result.iter().cloned().collect();
        for p1 in &pairs {
            for p2 in &pairs {
                if let (Value::Tuple(t1), Value::Tuple(t2)) = (p1, p2)
                    && t1.len() == 2
                    && t2.len() == 2
                    && t1[1] == t2[0]
                {
                    let new_pair = Value::tuple(vec![t1[0].clone(), t2[1].clone()]);
                    if !result.contains(&new_pair) {
                        result.insert(new_pair);
                        changed = true;
                    }
                }
            }
        }
    }
    for pair in result.clone() {
        if let Value::Tuple(t) = pair
            && t.len() == 2
        {
            result.insert(Value::tuple(vec![t[0].clone(), t[0].clone()]));
            result.insert(Value::tuple(vec![t[1].clone(), t[1].clone()]));
        }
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
        set.insert(eval_component(e, env, defs)?);
    }
    Ok(Value::set(set))
}

fn set_range_value(lo: &Expr, hi: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let l = eval_int(lo, env, defs)?;
    let h = eval_int(hi, env, defs)?;
    let set: BTreeSet<Value> = (l..=h).map(Value::Int).collect();
    Ok(Value::set(set))
}

fn set_filter_value(
    var: &Arc<str>,
    domain: &Expr,
    predicate: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    if let Expr::Powerset(inner) = domain
        && let Some(constraint) = detect_cardinality_constraint(predicate, var, env, defs)
    {
        let base_set = eval_set(inner, env, defs)?;
        let elements: Vec<_> = base_set.into_iter().collect();
        return Ok(Value::set(generate_subsets_with_constraint(
            &elements, constraint,
        )));
    }

    let domain_vals = eval_set(domain, env, defs)?;
    let mut result = BTreeSet::new();
    let prev = env.remove(var);
    for val in domain_vals {
        env.insert(var.clone(), val.clone());
        if eval_bool(predicate, env, defs)? {
            result.insert(val);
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
    Ok(Value::set(result))
}

fn set_map_value(
    var: &Arc<str>,
    domain: &Expr,
    body: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let domain_vals = eval_set(domain, env, defs)?;
    let mut result = BTreeSet::new();
    let prev = env.remove(var);
    for val in domain_vals {
        env.insert(var.clone(), val);
        result.insert(eval_component(body, env, defs)?);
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
    let ls = eval(l, env, defs)?;
    let rs = eval(r, env, defs)?;
    union_of_values(ls, rs)
}

fn union_of_values(left: Value, right: Value) -> Result<Value> {
    if (is_infinite(&left) || is_infinite(&right))
        && let (Some(l), Some(r)) = (IntegerSet::of(&left), IntegerSet::of(&right))
    {
        return Ok(l.union(&r).into_value());
    }
    let mut elements = set_elements(left)?;
    elements.extend(set_elements(right)?);
    Ok(Value::set(elements))
}

/// `l \cap r`, built from the elements of a side that can be enumerated, each
/// tested for membership in the other side when that one is infinite or decides
/// membership from its expression (`SUBSET S`, `[D -> R]`, `Seq(S)`).
fn intersect_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let before = Enumerations::so_far();
    let sides = match (is_structural_set_expr(l), is_structural_set_expr(r)) {
        (false, true) => Some((l, r)),
        (true, false) => Some((r, l)),
        _ => None,
    };
    if let Some((source, set)) = sides
        && let Ok(kept) = filter_by_membership(source, set, true, env, defs)
        && !before.added()
    {
        return Ok(kept);
    }
    let before = Enumerations::so_far();
    if let (Ok(ls), Ok(rs)) = (eval(l, env, defs), eval(r, env, defs))
        && (!before.added()
            || (truncated(l, env, defs)?.is_none() && truncated(r, env, defs)?.is_none()))
    {
        return match (is_infinite(&ls), is_infinite(&rs)) {
            (true, true) => match (IntegerSet::of(&ls), IntegerSet::of(&rs)) {
                (Some(ls), Some(rs)) => Ok(ls.intersection(&rs).into_value()),
                _ => Ok(Value::set(&set_elements(ls)? & &set_elements(rs)?)),
            },
            (false, true) => values_in(set_elements(ls)?, &rs, true),
            (true, false) => values_in(set_elements(rs)?, &ls, true),
            (false, false) => Ok(Value::set(&set_elements(ls)? & &set_elements(rs)?)),
        };
    }
    let from_right = unbounded(l, env, defs)?.is_some()
        && (unbounded(r, env, defs)?.is_none() || truncated(l, env, defs)?.is_none());
    before.forget_added();
    if from_right {
        filter_by_membership(r, l, true, env, defs)
    } else {
        filter_by_membership(l, r, true, env, defs)
    }
}

/// `l \ r`, with the elements of `l` tested for membership in `r` when `r` is
/// infinite or decides membership from its expression.
fn set_minus_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    if is_structural_set_expr(r) && !is_structural_set_expr(l) {
        return filter_by_membership(l, r, false, env, defs);
    }
    let before = Enumerations::so_far();
    if let (Ok(ls), Ok(rs)) = (eval(l, env, defs), eval(r, env, defs))
        && (!before.added()
            || (truncated(l, env, defs)?.is_none() && truncated(r, env, defs)?.is_none()))
    {
        return difference_of_values(ls, rs);
    }
    before.forget_added();
    filter_by_membership(l, r, false, env, defs)
}

pub(crate) fn difference_of_values(left: Value, right: Value) -> Result<Value> {
    match (is_infinite(&left), is_infinite(&right)) {
        (true, _) => match (IntegerSet::of(&left), IntegerSet::of(&right)) {
            (Some(l), Some(r)) => Ok(l.difference(&r).into_value()),
            _ => Ok(Value::set(&set_elements(left)? - &set_elements(right)?)),
        },
        (false, true) => values_in(set_elements(left)?, &right, false),
        (false, false) => Ok(Value::set(&set_elements(left)? - &set_elements(right)?)),
    }
}

/// The `elements` whose membership in the set `set` is `kept`.
fn values_in(elements: BTreeSet<Value>, set: &Value, kept: bool) -> Result<Value> {
    let mut result = BTreeSet::new();
    for element in elements {
        if value_contains(set, &element)? == kept {
            result.insert(element);
        }
    }
    Ok(Value::set(result))
}

/// The elements of `source` whose membership in `set` is `kept`.
fn filter_by_membership(
    source: &Expr,
    set: &Expr,
    kept: bool,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let mut result = BTreeSet::new();
    for element in eval_set(source, env, defs)? {
        if in_set_symbolic(&element, set, env, defs)? == kept {
            result.insert(element);
        }
    }
    Ok(Value::set(result))
}

fn cartesian_value(operands: &[Expr], env: &mut Env, defs: &Definitions) -> Result<Value> {
    let sets: Vec<BTreeSet<Value>> = operands
        .iter()
        .map(|op| eval_set(op, env, defs))
        .collect::<Result<_>>()?;
    let mut acc: Vec<Vec<Value>> = vec![Vec::new()];
    for s in &sets {
        let mut next = Vec::with_capacity(acc.len() * s.len());
        for prefix in &acc {
            for v in s {
                let mut t = prefix.clone();
                t.push(v.clone());
                next.push(t);
            }
        }
        acc = next;
    }
    Ok(Value::set(acc.into_iter().map(Value::tuple).collect()))
}

fn subset_value(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let before = Enumerations::so_far();
    let ls = match eval(l, env, defs) {
        Ok(Value::Set(ls)) if !before.added() || truncated(l, env, defs)?.is_none() => ls,
        Ok(set) if matches!(set, Value::Set(_)) || is_infinite(&set) => {
            return Ok(Value::Bool(infinite_subset(l, r, env, defs)?));
        }
        Ok(other) => return Err(EvalError::type_mismatch("Set", other)),
        Err(error) => {
            return match unbounded(l, env, defs) {
                Ok(Some(_)) => Ok(Value::Bool(infinite_subset(l, r, env, defs)?)),
                _ => Err(error),
            };
        }
    };
    if !is_symbolic_set_expr(r, env, defs)? {
        let before = Enumerations::so_far();
        match eval(r, env, defs)? {
            Value::Set(rs) if !before.added() => {
                return Ok(Value::Bool(ls.is_subset(&rs)));
            }
            Value::Set(_) => before.forget_added(),
            set if is_infinite(&set) => {}
            other => return Err(EvalError::type_mismatch("Set", other)),
        }
    }
    for elem in ls.iter() {
        if !in_set_symbolic(elem, r, env, defs)? {
            return Ok(Value::Bool(false));
        }
    }
    Ok(Value::Bool(true))
}

fn powerset_value(e: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let set = eval(e, env, defs)?;
    if is_infinite(&set) {
        return Err(EvalError::domain_error(format!(
            "cannot enumerate SUBSET of the infinite set {}",
            format_value(&set)
        )));
    }
    let s = set_elements(set)?;
    let elements: Vec<_> = s.into_iter().collect();
    let n = elements.len();
    let max = crate::eval::enum_caps().powerset;
    if n > max {
        return Err(EvalError::domain_error(format!(
            "SUBSET of set with {} elements is too large (max {})",
            n, max
        )));
    }
    let mut result = BTreeSet::new();
    for mask in 0..(1u64 << n) {
        let mut subset = BTreeSet::new();
        for (i, elem) in elements.iter().enumerate() {
            if mask & (1 << i) != 0 {
                subset.insert(elem.clone());
            }
        }
        result.insert(Value::set(subset));
    }
    Ok(Value::set(result))
}

fn cardinality_value(e: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let before = Enumerations::so_far();
    let set = eval(e, env, defs)?;
    if is_infinite(&set) {
        return Err(EvalError::domain_error(format!(
            "cannot compute the cardinality of the infinite set {}",
            format_value(&set)
        )));
    }
    if before.added()
        && let Some(name) = truncated(e, env, defs)?
    {
        return size(e, env, defs)?
            .map(Value::Int)
            .ok_or_else(|| undecided("a cardinality", &name));
    }
    Ok(Value::Int(set_elements(set)?.len() as i64))
}

fn is_finite_set_value(e: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let before = Enumerations::so_far();
    let set = eval(e, env, defs)?;
    if is_infinite(&set) {
        return Ok(Value::Bool(false));
    }
    if before.added()
        && let Some(name) = truncated(e, env, defs)?
    {
        return size(e, env, defs)?
            .map(|_| Value::Bool(true))
            .ok_or_else(|| undecided("whether a set is finite", &name));
    }
    match set {
        Value::Set(_) => Ok(Value::Bool(true)),
        other => Err(EvalError::type_mismatch("Set", other)),
    }
}

fn big_union_value(e: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let outer = eval_set(e, env, defs)?;
    let (infinite, finite): (Vec<Value>, Vec<Value>) = outer.into_iter().partition(is_infinite);
    let mut result = BTreeSet::new();
    for val in finite {
        match val {
            Value::Set(inner) => result.extend(Arc::unwrap_or_clone(inner)),
            other => {
                return Err(EvalError::TypeMismatch {
                    expected: "Set",
                    got: other,
                    context: Some("UNION element"),
                    span: None,
                });
            }
        }
    }
    infinite
        .into_iter()
        .try_fold(Value::set(result), union_of_values)
}

fn exists_value(
    var: &Arc<str>,
    domain: &Expr,
    body: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let dom = eval_set(domain, env, defs)?;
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
    let dom = eval_set(domain, env, defs)?;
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
    let dom = eval_set(domain, env, defs)?;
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
    let fval = eval(f, env, defs)?;
    let av = eval(arg, env, defs)?;
    apply_fn_value(fval, av)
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
    match name.as_ref() {
        "BitAnd" => {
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
        "BitOr" => {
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
        "BitXor" => {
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
        "BitNot" => {
            if args.len() != 1 {
                return Err(EvalError::domain_error(format!(
                    "BitNot expects 1 arg, got {}",
                    args.len()
                )));
            }
            let a = eval_int(&args[0], env, defs)?;
            return Ok(Value::Int(!a));
        }
        "ShiftLeft" | "LeftShift" => {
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
        "ShiftRight" | "RightShift" => {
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
                name,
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
        eval_call(body, params, args, env, defs, defs, false)
    } else {
        Err(EvalError::undefined_var_with_env(name.clone(), env, defs))
    }
}

fn fn_merge_value(left: &Expr, right: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let lv = eval(left, env, defs)?;
    let rv = eval(right, env, defs)?;
    match (lv.as_function_map(), rv.as_function_map()) {
        (Some(mut lf), Some(rf)) => {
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
    let v = eval_component(val, env, defs)?;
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
                crate::ast::infix_display(crate::ast::definition_display(name)),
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
            crate::ast::infix_display(name)
        )))
    }
}

fn except_value(
    f: &Expr,
    updates: &[(Vec<Expr>, Expr)],
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let base = eval(f, env, defs)?;
    let mut result = base.clone();

    for (keys, val) in updates {
        let mut key_vals = Vec::new();
        for k in keys {
            key_vals.push(eval(k, env, defs)?);
        }

        let old_val = get_nested(&result, &key_vals)?;
        let at_key: Arc<str> = "@".into();
        let prev_at = env.insert(at_key.clone(), old_val);
        let v = eval_component(val, env, defs)?;
        match prev_at {
            Some(old) => {
                env.insert(at_key, old);
            }
            None => {
                env.remove(&at_key);
            }
        }

        if !result.is_function() {
            return Err(EvalError::domain_error(
                "EXCEPT requires a record, function or sequence",
            ));
        }
        result = update_nested_value(&result, &key_vals, v)?;
    }
    Ok(result)
}

fn old_value_value(env: &mut Env) -> Result<Value> {
    let at_key: Arc<str> = "@".into();
    env.get(&at_key)
        .cloned()
        .ok_or(EvalError::domain_error("@ used outside EXCEPT".to_string()))
}

/// `DOMAIN f`. As in TLC, the domain of a function constructor or definition is
/// taken without evaluating its values only for a recursive function definition
/// and over a domain that cannot be enumerated (`[n \in Nat |-> e]`); otherwise
/// the function is built, so an error in one of its values is raised. A function
/// definition that reads no state is built once per run.
fn domain_value(f: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let built_once = match f {
        Expr::Var(name) if !env.contains_key(name) => {
            function_definition(name, defs).and_then(|definition| {
                let (_, body) = defs.get(name)?;
                let vars = super::global_state::state_vars_in_scope()?;
                let key = (name.clone(), Arc::as_ptr(body) as usize);
                let constant = super::global_state::constant_function(&key, || {
                    !super::ast_utils::references_state(body, &vars, defs)
                });
                let read: Vec<Value> = env
                    .iter()
                    .filter(|(bound, _)| super::ast_utils::expr_references(body, bound))
                    .map(|(_, value)| value.clone())
                    .collect();
                constant.then_some((definition, (key, read)))
            })
        }
        _ => None,
    };
    if let Some((definition, key)) = &built_once
        && super::global_state::constant_function_built(key)
    {
        return eval(definition.domain, env, defs);
    }
    if let Some(domain) = unenumerated_domain(f, env, defs)? {
        return eval(domain, env, defs);
    }
    let domain = domain_of_value(eval(f, env, defs)?)?;
    if let Some((_, key)) = built_once {
        super::global_state::note_constant_function_built(key);
    }
    Ok(domain)
}

/// The domain of the function `f` when `DOMAIN f` takes it without building the
/// function: that of a recursive definition, or one that is not enumerated
/// ([`is_unenumerated_domain`]).
pub(crate) fn unenumerated_domain<'a>(
    f: &'a Expr,
    env: &mut Env,
    defs: &'a Definitions,
) -> Result<Option<&'a Expr>> {
    let (definition, recursive) = match f {
        Expr::Var(name) if !env.contains_key(name) => match function_definition(name, defs) {
            Some(definition) => {
                let recursive = super::ast_utils::expr_references(definition.body, name);
                (definition, recursive)
            }
            None => return Ok(None),
        },
        Expr::FnDef(..) => match FunctionDefinition::of(f) {
            Some(definition) => (definition, false),
            None => return Ok(None),
        },
        _ => return Ok(None),
    };
    let taken = recursive || is_unenumerated_domain(definition.domain, env, defs)?;
    Ok(taken.then_some(definition.domain))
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
        other => Err(EvalError::type_mismatch_ctx(
            "Fn, Sequence or Record",
            other,
            "DOMAIN",
        )),
    }
}

/// Whether `DOMAIN` of a function over `domain` takes the domain without its
/// values, as TLC does for a set it does not enumerate: one written as such
/// ([`is_infinite_in_tlc`]), or whose value is `Nat` or `Int` however it is
/// reached (an `IF`, a `CHOOSE`, an instance's definition).
fn is_unenumerated_domain(domain: &Expr, env: &mut Env, defs: &Definitions) -> Result<bool> {
    if is_infinite_in_tlc(domain, env, defs)?
        || super::helpers::is_non_enumerable_set_expr(domain, env, defs)?
    {
        return Ok(true);
    }
    Ok(is_infinite(&eval(domain, env, defs)?))
}

/// Whether TLC finds the set `expr` infinite, so `DOMAIN` of a function over it
/// does not enumerate it: `Nat`, `Int` (which the search bounds) or `STRING`,
/// `Seq(S)`, or a set built from one by a filter, `SUBSET`, a union, a
/// difference, a product or an intersection of two, directly, through a
/// definition that names it, a constant the cfg substitutes by one (`S <- Pos`),
/// or a branch of an `IF` or `CASE`. TLC enumerates a map, a function set and a record
/// set, and fails over an infinite one, so those are not counted.
fn is_infinite_in_tlc(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<bool> {
    let any = |sets: &[&Expr], env: &mut Env| -> Result<bool> {
        for set in sets {
            if is_infinite_in_tlc(set, env, defs)? {
                return Ok(true);
            }
        }
        Ok(false)
    };
    Ok(match expr {
        Expr::Var(name) if !env.contains_key(name) => match defs.get(name) {
            Some((params, body)) if params.is_empty() => is_infinite_in_tlc(body, env, defs)?,
            _ => is_infinite(&eval(expr, env, defs)?),
        },
        Expr::Var(name) => match super::global_state::substituted_constant(name)
            .and_then(|target| defs.get(&target).cloned())
        {
            Some((params, body)) if params.is_empty() => is_infinite_in_tlc(&body, env, defs)?,
            _ => is_infinite(&eval(expr, env, defs)?),
        },
        Expr::SeqSet(_) => true,
        Expr::If(_, then, otherwise) => any(&[then, otherwise], env)?,
        Expr::Case(branches) => any(
            &branches.iter().map(|(_, set)| set).collect::<Vec<_>>(),
            env,
        )?,
        Expr::SetFilter(_, domain, _) | Expr::Powerset(domain) => {
            is_infinite_in_tlc(domain, env, defs)?
        }
        Expr::SetMinus(l, _) => is_infinite_in_tlc(l, env, defs)?,
        Expr::Intersect(l, r) => {
            is_infinite_in_tlc(l, env, defs)? && is_infinite_in_tlc(r, env, defs)?
        }
        Expr::Union(l, r) => any(&[l, r], env)?,
        Expr::Cartesian(sets) => any(&sets.iter().collect::<Vec<_>>(), env)?,
        _ => false,
    })
}

fn function_set_value(
    domain: &Expr,
    codomain: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let dom = eval_set(domain, env, defs)?;
    let cod = eval_set(codomain, env, defs)?;

    fn enumerate_functions(
        keys: &[Value],
        codomain: &BTreeSet<Value>,
    ) -> Vec<BTreeMap<Value, Value>> {
        if keys.is_empty() {
            return vec![BTreeMap::new()];
        }
        let key = &keys[0];
        let rest = &keys[1..];
        let sub_fns = enumerate_functions(rest, codomain);
        let mut result = Vec::new();
        for val in codomain {
            for sub_fn in &sub_fns {
                let mut f = sub_fn.clone();
                f.insert(key.clone(), val.clone());
                result.push(f);
            }
        }
        result
    }

    let keys: Vec<Value> = dom.into_iter().collect();
    let functions = enumerate_functions(&keys, &cod);
    let set: BTreeSet<Value> = functions
        .into_iter()
        .map(|f| fn_as_tuple(&f).map(Value::tuple).unwrap_or(Value::func(f)))
        .collect();
    Ok(Value::set(set))
}

fn record_lit_value(
    fields: &[(Arc<str>, Expr)],
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let mut rec = BTreeMap::new();
    for (name, expr) in fields {
        rec.insert(name.clone(), eval_component(expr, env, defs)?);
    }
    Ok(Value::record(rec))
}

fn record_set_value(
    fields: &[(Arc<str>, Expr)],
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let mut field_domains: Vec<(Arc<str>, Vec<Value>)> = Vec::new();
    for (name, domain_expr) in fields {
        let domain = eval_set(domain_expr, env, defs)?;
        field_domains.push((name.clone(), domain.into_iter().collect()));
    }
    let result = cartesian_product_records(&field_domains);
    Ok(Value::set(result.into_iter().map(Value::record).collect()))
}

fn record_access_value(
    rec: &Expr,
    field: &Arc<str>,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let rv = eval_record(rec, env, defs)?;
    rv.get(field)
        .cloned()
        .ok_or_else(|| EvalError::domain_error(format!("field '{}' not in record", field)))
}

fn tuple_lit_value(elems: &[Expr], env: &mut Env, defs: &Definitions) -> Result<Value> {
    let mut tup = Vec::new();
    for e in elems {
        tup.push(eval_component(e, env, defs)?);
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
    note_effect();
    let set = eval_set(set_expr, env, defs)?;
    if set.is_empty() {
        return Err(EvalError::domain_error("RandomElement of empty set"));
    }
    let elements: Vec<_> = set.into_iter().collect();
    let idx = RNG.with(|rng| rng.borrow_mut().usize(..elements.len()));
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
                "distinct" => Ok(Value::Int(stats.distinct)),
                "level" => Ok(Value::Int(stats.level)),
                "diameter" => Ok(Value::Int(stats.diameter)),
                "queue" => Ok(Value::Int(stats.queue)),
                "duration" => Ok(Value::Int(stats.duration)),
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

fn is_a_bag_value(bag_expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let v = eval(bag_expr, env, defs)?;
    if let Some(f) = v.as_function_map() {
        for count in f.values() {
            if let Value::Int(n) = count {
                if *n < 1 {
                    return Ok(Value::Bool(false));
                }
            } else {
                return Ok(Value::Bool(false));
            }
        }
        Ok(Value::Bool(true))
    } else {
        Ok(Value::Bool(false))
    }
}

fn bag_to_set_value(bag_expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let f = eval_fn(bag_expr, env, defs)?;
    let dom: BTreeSet<Value> = f.keys().cloned().collect();
    Ok(Value::set(dom))
}

fn set_to_bag_value(set_expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let s = eval_set(set_expr, env, defs)?;
    let mut bag = BTreeMap::new();
    for elem in s {
        bag.insert(elem, Value::Int(1));
    }
    Ok(Value::func(bag))
}

fn bag_in_value(
    elem_expr: &Expr,
    bag_expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let elem = eval(elem_expr, env, defs)?;
    let bag = eval_fn(bag_expr, env, defs)?;
    if let Some(Value::Int(count)) = bag.get(&elem) {
        Ok(Value::Bool(*count >= 1))
    } else {
        Ok(Value::Bool(false))
    }
}

fn bag_add_value(left: &Expr, right: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let b1 = eval_fn(left, env, defs)?;
    let b2 = eval_fn(right, env, defs)?;
    let mut result = b1.clone();
    for (elem, count) in b2 {
        let c2 = if let Value::Int(n) = count { n } else { 0 };
        let c1 = result
            .get(&elem)
            .and_then(|v| {
                if let Value::Int(n) = v {
                    Some(*n)
                } else {
                    None
                }
            })
            .unwrap_or(0);
        result.insert(elem, Value::Int(c1 + c2));
    }
    Ok(Value::func(result))
}

fn bag_sub_value(left: &Expr, right: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let b1 = eval_fn(left, env, defs)?;
    let b2 = eval_fn(right, env, defs)?;
    let mut result = BTreeMap::new();
    for (elem, count) in &b1 {
        let c1 = if let Value::Int(n) = count { *n } else { 0 };
        let c2 = b2
            .get(elem)
            .and_then(|v| {
                if let Value::Int(n) = v {
                    Some(*n)
                } else {
                    None
                }
            })
            .unwrap_or(0);
        let diff = c1 - c2;
        if diff > 0 {
            result.insert(elem.clone(), Value::Int(diff));
        }
    }
    Ok(Value::func(result))
}

fn bag_union_value(bags_expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let bags_set = eval_set(bags_expr, env, defs)?;
    let mut result: BTreeMap<Value, Value> = BTreeMap::new();
    for bag_val in bags_set {
        if let Some(bag) = bag_val.as_function_map() {
            for (elem, count) in bag {
                let c_new = if let Value::Int(n) = count { n } else { 0 };
                let c_old = result
                    .get(&elem)
                    .and_then(|v| {
                        if let Value::Int(n) = v {
                            Some(*n)
                        } else {
                            None
                        }
                    })
                    .unwrap_or(0);
                result.insert(elem, Value::Int(c_old + c_new));
            }
        } else {
            return Err(EvalError::TypeMismatch {
                expected: "Bag (Fn)",
                got: bag_val,
                context: Some("BagUnion element"),
                span: None,
            });
        }
    }
    Ok(Value::func(result))
}

fn sq_subseteq_value(
    left: &Expr,
    right: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let b1 = eval_fn(left, env, defs)?;
    let b2 = eval_fn(right, env, defs)?;
    for (elem, count) in &b1 {
        let c1 = if let Value::Int(n) = count { *n } else { 0 };
        let c2 = b2
            .get(elem)
            .and_then(|v| {
                if let Value::Int(n) = v {
                    Some(*n)
                } else {
                    None
                }
            })
            .unwrap_or(0);
        if c1 > c2 {
            return Ok(Value::Bool(false));
        }
    }
    Ok(Value::Bool(true))
}

fn sub_bag_value(bag_expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let bag = eval_fn(bag_expr, env, defs)?;
    let elements: Vec<(Value, i64)> = bag
        .iter()
        .filter_map(|(elem, count)| {
            if let Value::Int(n) = count {
                Some((elem.clone(), *n))
            } else {
                None
            }
        })
        .collect();
    let max = crate::eval::enum_caps().subbag;
    if elements.iter().map(|(_, c)| *c).sum::<i64>() > max as i64 {
        return Err(EvalError::domain_error(format!(
            "SubBag of bag with more than {} total copies is too large",
            max
        )));
    }
    let mut result_set = BTreeSet::new();
    enumerate_subbags(&elements, 0, BTreeMap::new(), &mut result_set);
    Ok(Value::set(result_set))
}

fn bag_of_all_value(
    expr: &Expr,
    bag_expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let bag = eval_fn(bag_expr, env, defs)?;
    let mut result: BTreeMap<Value, Value> = BTreeMap::new();
    if let Expr::Lambda(params, body) = expr {
        if params.len() != 1 {
            return Err(EvalError::domain_error(
                "BagOfAll expects a single-argument lambda",
            ));
        }
        let prev = env.remove(&params[0]);
        for (elem, count) in bag {
            let c = if let Value::Int(n) = count { n } else { 0 };
            env.insert(params[0].clone(), elem);
            let mapped = eval(body, env, defs)?;
            let prev_count = result
                .get(&mapped)
                .and_then(|v| {
                    if let Value::Int(n) = v {
                        Some(*n)
                    } else {
                        None
                    }
                })
                .unwrap_or(0);
            result.insert(mapped, Value::Int(prev_count + c));
        }
        match prev {
            Some(old) => {
                env.insert(params[0].clone(), old);
            }
            None => {
                env.remove(&params[0]);
            }
        }
    } else {
        return Err(EvalError::domain_error(
            "BagOfAll requires a LAMBDA expression",
        ));
    }
    Ok(Value::func(result))
}

fn bag_cardinality_value(bag_expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let bag = eval_fn(bag_expr, env, defs)?;
    let mut total = 0i64;
    for count in bag.values() {
        if let Value::Int(n) = count {
            total += n;
        }
    }
    Ok(Value::Int(total))
}

fn copies_in_value(
    elem_expr: &Expr,
    bag_expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let elem = eval(elem_expr, env, defs)?;
    let bag = eval_fn(bag_expr, env, defs)?;
    if let Some(Value::Int(count)) = bag.get(&elem) {
        Ok(Value::Int(*count))
    } else {
        Ok(Value::Int(0))
    }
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

fn let_value(
    var: &Arc<str>,
    binding: &Expr,
    body: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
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
        let bound = std::slice::from_ref(var);
        let binding_arg = std::slice::from_ref(binding);
        if super::ast_utils::is_operator_reference(binding, env, defs)
            || primed_binding_read_by_enabled(var, binding, body, defs)
            || super::ast_utils::let_reaches_primed(var, binding, body, defs)
        {
            return eval_substituted(body, bound, binding_arg, env, defs);
        }
        let before = Enumerations::so_far();
        let val = match eval(binding, env, defs) {
            Ok(_) if before.added() && truncated(binding, env, defs)?.is_some() => {
                before.forget_added();
                return eval_substituted(body, bound, binding_arg, env, defs);
            }
            Ok(value) => value,
            Err(_) if super::ast_utils::contains_prime_ref(binding, defs) => {
                return eval_substituted(body, bound, binding_arg, env, defs);
            }
            Err(e) => match deferred_argument(&e, binding, env, defs) {
                Some(lazy) => {
                    let DeferredBody {
                        body,
                        defs: extended,
                        errors,
                    } = with_deferred_definitions(body, vec![(var.clone(), lazy)], env, defs);
                    return super::global_state::with_deferred_errors(errors, || {
                        eval(&body, env, extended.as_ref().unwrap_or(defs))
                    });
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
                    None if super::global_state::is_value_bound_name(var) => {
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
    let vars = enabled_state_vars()?;
    let current = current_state(&vars, env, defs)?;
    action_enabled(action, &current, &vars, env, defs)
}

/// The state variables `ENABLED` reads, or an error outside a check.
fn enabled_state_vars() -> Result<Vec<Arc<str>>> {
    super::global_state::state_vars_in_scope().ok_or_else(|| {
        EvalError::domain_error(
            "ENABLED can be evaluated only in an invariant, a PROPERTY, or a liveness \
             check, not while generating states",
        )
    })
}

/// The values `env` gives `vars`.
fn current_state(vars: &[Arc<str>], env: &Env, defs: &Definitions) -> Result<crate::ast::State> {
    let values = vars
        .iter()
        .map(|var| {
            env.get(var)
                .cloned()
                .ok_or_else(|| EvalError::undefined_var_with_env(var.clone(), env, defs))
        })
        .collect::<Result<Vec<Value>>>()?;
    Ok(crate::ast::State { values })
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
    let state_vars = enabled_state_vars()?;
    let mut current = current_state(&state_vars, env, defs)?;
    let mut vars = state_vars;
    for (name, value) in bindings {
        let value = eval(value, env, defs)?;
        match vars.iter().position(|var| var == name) {
            Some(index) => current.values[index] = value,
            None => {
                current.values.push(value);
                vars.push(name.clone());
            }
        }
    }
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
    Current(Option<&'a Arc<str>>, FunctionDefinition<'a>),
    Next(&'a Arc<str>, FunctionDefinition<'a>),
    Instance(&'a Arc<str>, Arc<str>, Definitions),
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
                Ok((key, instance_defs)) => FunctionTarget::Instance(op, key, instance_defs),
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
        FunctionTarget::Current(name, definition) => {
            apply_function(name, &definition, key, env, defs)
        }
        FunctionTarget::Next(name, definition) => in_next_state(name, env, |env| {
            apply_function_anew(Some(name), &definition, key, env, defs)
        }),
        FunctionTarget::Instance(op, scoped, instance_defs) => {
            match function_definition(&scoped, &instance_defs) {
                Some(definition) => {
                    apply_function(Some(&scoped), &definition, key, env, &instance_defs)
                }
                None => Err(EvalError::domain_error(format!("`{op}` is not a function"))),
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
            function_definition(op, instance_defs)?;
            Some((name, instance_defs.clone()))
        })?,
        Expr::FnCall(name, args) => {
            let parameterized = PARAMETERIZED_INSTANCES.with(|instances| {
                let instances = instances.borrow();
                let parameterized = instances.get(name)?;
                function_definition(
                    &crate::ast::instance_key(name, op),
                    &parameterized.module_defs,
                )?;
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
