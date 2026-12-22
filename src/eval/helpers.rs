use super::Definitions;
use super::bounded_integers::{Enumerations, is_infinite, set_elements};
use super::compare::{
    MembersKind, every_part_contained, not_a_member_kind, not_in_interval, operand, set_contains,
    set_values_equal, value_contains,
};
use super::core::{eval, unenumerated_domain};
use super::error::{EvalError, Result};
use super::infinite_sets::{instance_operator, stands_for, truncated, unbounded, undecided};
use crate::ast::{Env, Expr, IntDomain, Value};
use crate::checker::format_value;
use crate::integer_set::IntegerSet;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub(crate) fn apply_fn_value(fval: Value, key: Value) -> Result<Value> {
    match fval {
        Value::Fn(fv) => fv.get(&key).cloned().ok_or_else(|| {
            EvalError::domain_error(format!("key {} not in function domain", format_value(&key)))
        }),
        Value::Tuple(tv) => {
            if let Value::Int(idx) = key {
                let i = idx as usize;
                if i >= 1 && i <= tv.len() {
                    Ok(tv[i - 1].clone())
                } else {
                    Err(EvalError::domain_error(format!(
                        "sequence index {} out of bounds (sequence has {} elements)",
                        idx,
                        tv.len()
                    )))
                }
            } else {
                Err(EvalError::TypeMismatch {
                    expected: "Int",
                    got: key,
                    context: Some("sequence index"),
                    span: None,
                })
            }
        }
        Value::Record(rec) => {
            if let Value::Str(field) = &key {
                rec.get(field).cloned().ok_or_else(|| {
                    EvalError::domain_error(format!(
                        "key {} not in function domain",
                        format_value(&key)
                    ))
                })
            } else {
                Err(EvalError::TypeMismatch {
                    expected: "Str",
                    got: key,
                    context: Some("record field"),
                    span: None,
                })
            }
        }
        other => Err(EvalError::TypeMismatch {
            expected: "Fn, Tuple or Record",
            got: other,
            context: Some("function application"),
            span: None,
        }),
    }
}

pub(crate) fn eval_bool(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<bool> {
    match eval(expr, env, defs)? {
        Value::Bool(b) => Ok(b),
        other => Err(EvalError::TypeMismatch {
            expected: "Bool",
            got: other,
            context: None,
            span: None,
        }),
    }
}

pub(crate) fn eval_int(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<i64> {
    match eval(expr, env, defs)? {
        Value::Int(i) => Ok(i),
        other => Err(EvalError::TypeMismatch {
            expected: "Int",
            got: other,
            context: None,
            span: None,
        }),
    }
}

pub(crate) fn value_in_function_set(
    val: &Value,
    domain_expr: &Expr,
    codomain_expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
    let Some(val_domain) = val.function_domain() else {
        return match val {
            Value::Model(_) => Ok(false),
            _ => Err(not_a_member_kind(val, MembersKind::Functions)),
        };
    };
    if !is_function_domain(&val_domain, domain_expr, env, defs)? {
        return Ok(false);
    }
    let entries = val
        .as_function_map()
        .expect("function_domain succeeded, so the value is a function");
    every_part_contained(
        entries
            .values()
            .map(|v| in_set_symbolic(v, codomain_expr, env, defs)),
    )
}

/// Whether the domain `val_domain` of a function value is the set `expr`. A
/// function over an infinite set has a value on the elements within the bound
/// only, which a function on just those elements has too, so their domain is not
/// decided to be `expr` or not.
fn is_function_domain(
    val_domain: &BTreeSet<Value>,
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
    let before = Enumerations::so_far();
    let set = operand(eval(expr, env, defs))?;
    let infinite = if is_infinite(&set) {
        Some(format_value(&set))
    } else if before.added() {
        truncated(expr, env, defs)?
    } else {
        None
    };
    let domain = operand(set_elements(set))?;
    let equal = set_values_equal(val_domain, &domain)?;
    match infinite {
        Some(name) if equal => Err(EvalError::domain_error(format!(
            "cannot decide whether the domain of a function is the infinite set {name}, whose \
             elements are enumerated only within a bound"
        ))),
        _ => Ok(equal),
    }
}

pub(crate) fn is_structural_set_expr(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Powerset(_) | Expr::FunctionSet(_, _) | Expr::SeqSet(_) | Expr::RecordSet(_)
    )
}

pub(crate) fn is_symbolic_set_expr(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<bool> {
    Ok(match expr {
        Expr::Any => true,
        e if is_structural_set_expr(e) => true,
        Expr::Union(l, r) | Expr::Intersect(l, r) | Expr::SetMinus(l, r) => {
            is_symbolic_set_expr(l, env, defs)? || is_symbolic_set_expr(r, env, defs)?
        }
        Expr::Cartesian(sets) => sets.iter().try_fold(false, |found, set| -> Result<bool> {
            Ok(found || is_symbolic_set_expr(set, env, defs)?)
        })?,
        Expr::Var(name) => match env.get(name) {
            Some(value) => is_infinite(value),
            None => match defs.get(name) {
                Some((params, body)) if params.is_empty() => is_symbolic_set_expr(body, env, defs)?,
                _ => false,
            },
        },
        Expr::Lit(value) => is_infinite(value),
        Expr::SetFilter(_, domain, _) => is_lazy_filter_domain(domain, env, defs)?,
        Expr::If(_, then, otherwise) => {
            is_symbolic_set_expr(then, env, defs)? || is_symbolic_set_expr(otherwise, env, defs)?
        }
        Expr::Domain(function) => unenumerated_domain(function, env, defs)?.is_some(),
        _ => false,
    })
}

fn set_op_is_symbolic(l: &Expr, r: &Expr, env: &mut Env, defs: &Definitions) -> Result<bool> {
    Ok(is_symbolic_set_expr(l, env, defs)? || is_symbolic_set_expr(r, env, defs)?)
}

/// Whether `eval_set` cannot enumerate this set because it denotes an infinite
/// set (`Nat`/`Int`, `Seq(S)`, or a set-op/structural set built over one). Unlike
/// `is_symbolic_set_expr`, a finite structural set (`SUBSET {1,2}`, `[D -> {0,1}]`)
/// is enumerable, so this recurses into structural contents rather than treating
/// every structural set as symbolic. Mirrors what `eval_set` can actually build.
pub(crate) fn is_non_enumerable_set_expr(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
    Ok(match expr {
        Expr::SeqSet(_) => true,
        Expr::Var(_) => match eval(expr, env, defs)? {
            Value::IntSet(IntDomain::String) => true,
            value => super::global_state::symbolic_integers() && is_infinite(&value),
        },
        Expr::Powerset(e) => is_non_enumerable_set_expr(e, env, defs)?,
        Expr::FunctionSet(d, c) => {
            is_non_enumerable_set_expr(d, env, defs)? || is_non_enumerable_set_expr(c, env, defs)?
        }
        Expr::RecordSet(fields) => {
            for (_, ty) in fields {
                if is_non_enumerable_set_expr(ty, env, defs)? {
                    return Ok(true);
                }
            }
            false
        }
        Expr::Union(l, r) => {
            is_non_enumerable_set_expr(l, env, defs)? || is_non_enumerable_set_expr(r, env, defs)?
        }
        Expr::Intersect(l, r) => {
            is_non_enumerable_set_expr(l, env, defs)? && is_non_enumerable_set_expr(r, env, defs)?
        }
        Expr::SetMinus(l, _) => is_non_enumerable_set_expr(l, env, defs)?,
        Expr::Cartesian(sets) => sets.iter().try_fold(false, |found, set| -> Result<bool> {
            Ok(found || is_non_enumerable_set_expr(set, env, defs)?)
        })?,
        _ => false,
    })
}

/// A set resolved once for repeated membership tests: its values, an infinite
/// set, or a set whose membership is decided from its expression
/// without enumerating it.
pub(crate) enum ResolvedDomain {
    Concrete(Arc<BTreeSet<Value>>),
    Infinite(Value),
    Symbolic,
}

impl ResolvedDomain {
    pub(crate) fn resolve(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Self> {
        if is_symbolic_set_expr(expr, env, defs)? {
            return Ok(ResolvedDomain::Symbolic);
        }
        let before = Enumerations::so_far();
        match eval(expr, env, defs)? {
            Value::Set(_) if before.added() && truncated(expr, env, defs)?.is_some() => {
                Ok(ResolvedDomain::Symbolic)
            }
            Value::Set(s) => Ok(ResolvedDomain::Concrete(s)),
            set if is_infinite(&set) => Ok(ResolvedDomain::Infinite(set)),
            other => Err(EvalError::type_mismatch("Set", other)),
        }
    }

    /// Whether `val` belongs to the set `expr` was resolved from.
    pub(crate) fn contains(
        &self,
        val: &Value,
        expr: &Expr,
        env: &mut Env,
        defs: &Definitions,
    ) -> Result<bool> {
        match self {
            ResolvedDomain::Concrete(s) => set_contains(s, val),
            ResolvedDomain::Infinite(domain) => value_contains(domain, val),
            ResolvedDomain::Symbolic => in_set_symbolic(val, expr, env, defs),
        }
    }
}

/// `val`'s membership in both operands of a symbolic `\cup`, `\cap` or `\`,
/// each operand evaluated as TLC builds both sets before testing membership: an
/// error from evaluating an operand, or any error other than TLC's error for an
/// element it cannot compare with the members, is returned; that error itself is
/// kept for the operator to combine.
fn membership_in_both(
    val: &Value,
    left: &Expr,
    right: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<(Result<bool>, Result<bool>)> {
    let mut side = |set: &Expr| {
        let before = super::compare::operand_errors();
        let result = in_set_symbolic(val, set, env, defs);
        match result {
            Err(error)
                if super::compare::operand_errors() != before
                    || !matches!(error, EvalError::Incomparable { .. }) =>
            {
                Err(error)
            }
            kept => Ok(kept),
        }
    };
    let left = side(left)?;
    let right = side(right)?;
    Ok((left, right))
}

#[derive(Clone, Copy)]
enum MembershipOf {
    Union,
    Intersect,
    SetMinus,
}

/// `val`'s membership in `left` and `right` combined as the operator `of` does.
fn combine(
    of: MembershipOf,
    val: &Value,
    left: &Expr,
    right: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
    let sides = membership_in_both(val, left, right, env, defs)?;
    match (of, sides) {
        (MembershipOf::Union, (Ok(true), _) | (_, Ok(true))) => Ok(true),
        (MembershipOf::Union, (Ok(false), _) | (_, Ok(false))) => Ok(false),
        (MembershipOf::Intersect, (Ok(false), _) | (_, Ok(false))) => Ok(false),
        (MembershipOf::Intersect, (Ok(true), Ok(true))) => Ok(true),
        (MembershipOf::SetMinus, (Ok(false), _) | (_, Ok(true))) => Ok(false),
        (MembershipOf::SetMinus, (Ok(true), Ok(false))) => Ok(true),
        (_, (Err(incomparable), _) | (_, Err(incomparable))) => Err(incomparable),
    }
}

fn in_product(val: &Value, sets: &[Expr], env: &mut Env, defs: &Definitions) -> Result<bool> {
    match val {
        Value::Tuple(t) if t.len() == sets.len() => every_part_contained(
            t.iter()
                .zip(sets.iter())
                .map(|(elem, op)| in_set_symbolic(elem, op, env, defs)),
        ),
        _ => Ok(false),
    }
}

/// `val \in UNION sets` when `sets` has a single member set, written as `{S}` or
/// as `{e : x \in D}` over a one-element `D`: TLC tests `val` in that member
/// without building it, so a member such as `[0..3 -> Int]` is tested
/// symbolically. TLC sorts a set of two or more sets, which builds every member,
/// so `None` then, and the union is evaluated whole.
fn in_single_member_union(
    val: &Value,
    sets: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Option<Result<bool>> {
    match sets {
        Expr::SetEnum(parts) => match parts.as_slice() {
            [part] => Some(in_set_symbolic(val, part, env, defs)),
            _ => None,
        },
        Expr::SetMap(var, domain, part) => {
            let bindings = match eval_set(domain, env, defs) {
                Ok(bindings) => bindings,
                Err(error) => return Some(Err(error)),
            };
            if bindings.len() != 1 {
                return None;
            }
            let binding = bindings.into_iter().next()?;
            let prev = env.insert(var.clone(), binding);
            let membership = in_set_symbolic(val, part, env, defs);
            match prev {
                Some(old) => {
                    env.insert(var.clone(), old);
                }
                None => {
                    env.remove(var);
                }
            }
            Some(membership)
        }
        _ => None,
    }
}

/// Whether TLC keeps `S` in `{x \in S : P}` symbolic, testing membership in
/// the filter without building it. TLC reduces `A \cap B` to an enumerable set
/// when either side is enumerable, and `A \ B` when `A` is, then builds the
/// filter over it.
fn is_lazy_filter_domain(domain: &Expr, env: &mut Env, defs: &Definitions) -> Result<bool> {
    match domain {
        Expr::Intersect(left, right) => {
            Ok(is_lazy_filter_domain(left, env, defs)? && is_lazy_filter_domain(right, env, defs)?)
        }
        Expr::SetMinus(left, _) => is_lazy_filter_domain(left, env, defs),
        _ => is_symbolic_set_expr(domain, env, defs),
    }
}

/// The elements of a filter domain TLC enumerates, reduced as TLC reduces it:
/// of `A \cap B` only a side it enumerates is built, each element tested for
/// membership in the other side, and of `A \ B` the elements of `A` are tested
/// against `B`, so a symbolic side such as `Nat` or `Seq(S)` is never built.
fn filter_domain_elements(
    domain: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<BTreeSet<Value>> {
    match domain {
        Expr::Intersect(left, right) => {
            let left_lazy = operand(is_lazy_filter_domain(left, env, defs))?;
            let right_lazy = operand(is_lazy_filter_domain(right, env, defs))?;
            match (left_lazy, right_lazy) {
                (false, false) => {
                    let right = filter_domain_elements(right, env, defs)?;
                    Ok(filter_domain_elements(left, env, defs)?
                        .into_iter()
                        .filter(|element| right.contains(element))
                        .collect())
                }
                (false, true) => Ok(partition_by_membership(left, right, env, defs)?.0),
                (true, _) => Ok(partition_by_membership(right, left, env, defs)?.0),
            }
        }
        Expr::SetMinus(left, right) => {
            if operand(is_lazy_filter_domain(right, env, defs))? {
                Ok(partition_by_membership(left, right, env, defs)?.1)
            } else {
                let right = filter_domain_elements(right, env, defs)?;
                Ok(filter_domain_elements(left, env, defs)?
                    .into_iter()
                    .filter(|element| !right.contains(element))
                    .collect())
            }
        }
        _ => eval_set(domain, env, defs),
    }
}

/// The elements of the domain `source`, split into those in `other` and those
/// not, membership tested without building `other`.
fn partition_by_membership(
    source: &Expr,
    other: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<(BTreeSet<Value>, BTreeSet<Value>)> {
    let mut inside = BTreeSet::new();
    let mut outside = BTreeSet::new();
    for element in filter_domain_elements(source, env, defs)? {
        if in_set_symbolic(&element, other, env, defs)? {
            inside.insert(element);
        } else {
            outside.insert(element);
        }
    }
    Ok((inside, outside))
}

/// `val \in {x \in S : P}`. TLC builds the filter when `S` is a set it can
/// enumerate, or reduces to one ([`filter_domain_elements`]), evaluating `P` on
/// every element; for a set it keeps symbolic (`Nat`, `SUBSET T`, `[D -> R]`,
/// `Seq(T)`, a record set) it tests `val \in S`, then `P` with `x` bound to
/// `val`, so the set is not built.
fn in_set_filter(
    val: &Value,
    var: &Arc<str>,
    domain: &Expr,
    predicate: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
    if !operand(is_lazy_filter_domain(domain, env, defs))? {
        let elements = filter_domain_elements(domain, env, defs)?;
        let prev = env.remove(var);
        let kept = elements
            .into_iter()
            .try_fold(BTreeSet::new(), |mut kept, element| {
                env.insert(var.clone(), element.clone());
                if eval_bool(predicate, env, defs)? {
                    kept.insert(element);
                }
                Ok(kept)
            });
        match prev {
            Some(old) => {
                env.insert(var.clone(), old);
            }
            None => {
                env.remove(var);
            }
        }
        return set_contains(&kept?, val);
    }
    if !in_set_symbolic(val, domain, env, defs)? {
        return Ok(false);
    }
    let prev = env.insert(var.clone(), val.clone());
    let holds = eval_bool(predicate, env, defs);
    match prev {
        Some(old) => {
            env.insert(var.clone(), old);
        }
        None => {
            env.remove(var);
        }
    }
    holds
}

pub(crate) fn in_set_symbolic(
    val: &Value,
    set_expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
    match set_expr {
        Expr::Any => Ok(true),
        Expr::Powerset(inner) => {
            if is_infinite(val) {
                infinite_value_in_powerset(val, inner, env, defs)
            } else if let Value::Set(s) = val {
                let inner_domain = operand(ResolvedDomain::resolve(inner, env, defs))?;
                every_part_contained(
                    s.iter()
                        .map(|member| inner_domain.contains(member, inner, env, defs)),
                )
            } else {
                Err(not_a_member_kind(val, MembersKind::Subsets))
            }
        }
        Expr::FunctionSet(domain_expr, codomain_expr) => {
            value_in_function_set(val, domain_expr, codomain_expr, env, defs)
        }
        Expr::SeqSet(domain_expr) => {
            let seq = match val {
                Value::Tuple(t) => Some(t.as_ref().clone()),
                Value::Fn(f) => fn_as_tuple(f),
                _ => None,
            };
            if let Some(seq) = seq {
                let domain = operand(ResolvedDomain::resolve(domain_expr, env, defs))?;
                every_part_contained(
                    seq.iter()
                        .map(|e| domain.contains(e, domain_expr, env, defs)),
                )
            } else if let Value::Model(_) = val {
                Ok(false)
            } else {
                Err(not_a_member_kind(val, MembersKind::Sequences))
            }
        }
        Expr::RecordSet(fields) => {
            if let Value::Record(r) = val {
                if r.len() != fields.len() {
                    return Ok(false);
                }
                every_part_contained(fields.iter().map(|(name, type_expr)| match r.get(name) {
                    Some(field_val) => in_set_symbolic(field_val, type_expr, env, defs),
                    None => Ok(false),
                }))
            } else if matches!(val, Value::Model(_))
                || matches!(val, Value::Tuple(t) if t.is_empty())
            {
                Ok(false)
            } else {
                Err(not_a_member_kind(val, MembersKind::Records))
            }
        }
        Expr::SetRange(lo, hi) if !matches!(val, Value::Int(_) | Value::Model(_)) => {
            let lo = operand(eval_int(lo, env, defs))?;
            let hi = operand(eval_int(hi, env, defs))?;
            Err(not_in_interval(val, lo, hi))
        }
        Expr::Union(l, r) if operand(set_op_is_symbolic(l, r, env, defs))? => {
            combine(MembershipOf::Union, val, l, r, env, defs)
        }
        Expr::Intersect(l, r) if operand(set_op_is_symbolic(l, r, env, defs))? => {
            combine(MembershipOf::Intersect, val, l, r, env, defs)
        }
        Expr::SetMinus(l, r) if operand(set_op_is_symbolic(l, r, env, defs))? => {
            combine(MembershipOf::SetMinus, val, l, r, env, defs)
        }
        Expr::Cartesian(sets) if operand(is_symbolic_set_expr(set_expr, env, defs))? => {
            in_product(val, sets, env, defs)
        }
        Expr::BigUnion(sets) => match in_single_member_union(val, sets, env, defs) {
            Some(membership) => membership,
            None => in_evaluated_set(val, set_expr, env, defs),
        },
        Expr::If(cond, then, otherwise) => {
            let taken = if operand(eval_bool(cond, env, defs))? {
                then
            } else {
                otherwise
            };
            in_set_symbolic(val, taken, env, defs)
        }
        Expr::Domain(function) => match operand(unenumerated_domain(function, env, defs))? {
            Some(domain) => in_set_symbolic(val, domain, env, defs),
            None => in_evaluated_set(val, set_expr, env, defs),
        },
        Expr::Var(name) if !env.contains_key(name) => match defs.get(name) {
            Some((params, body)) if params.is_empty() && is_symbolic_set_expr(body, env, defs)? => {
                in_set_symbolic(val, body, env, defs)
            }
            _ => in_evaluated_set(val, set_expr, env, defs),
        },
        Expr::SetFilter(var, domain, predicate) => {
            in_set_filter(val, var, domain, predicate, env, defs)
        }
        Expr::FnCall(name, args) => match in_called_set(val, name, args, env, defs) {
            Some(membership) => membership,
            None => in_evaluated_set(val, set_expr, env, defs),
        },
        Expr::Let(var, binding, body) => match in_let_set(val, var, binding, body, env, defs) {
            Some(membership) => membership,
            None => in_evaluated_set(val, set_expr, env, defs),
        },
        _ => in_evaluated_set(val, set_expr, env, defs),
    }
}

/// `val \in LET var == binding IN body` with `var` bound to the binding's value,
/// as `eval` binds it, and membership tested in `body`: an inlined call such as
/// `Bounded(Nat)` is a `LET S == Nat IN UNION {...}`. `None` for an operator or
/// function definition, an operator or primed binding, or a binding whose
/// evaluation fails, which `eval` of the whole `LET` handles.
fn in_let_set(
    val: &Value,
    var: &Arc<str>,
    binding: &Expr,
    body: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Option<Result<bool>> {
    if super::ast_utils::parameterized_let_op(binding).is_some()
        || matches!(binding, Expr::FnDef(..))
        || super::ast_utils::is_operator_reference(binding, env, defs)
    {
        return None;
    }
    let before = Enumerations::so_far();
    let value = match eval(binding, env, defs) {
        Ok(value) if !before.added() => value,
        Ok(value) => match truncated(binding, env, defs) {
            Ok(None) => value,
            Ok(Some(_)) => {
                before.forget_added();
                return Some(in_substituted_set(val, var, binding, body, env, defs));
            }
            Err(error) => return Some(Err(error)),
        },
        Err(_) => match unbounded(binding, env, defs) {
            Ok(Some(_)) => return Some(in_substituted_set(val, var, binding, body, env, defs)),
            _ => return None,
        },
    };
    let prev = env.insert(var.clone(), value);
    let membership =
        super::global_state::with_value_bound_name(var, || in_set_symbolic(val, body, env, defs));
    match prev {
        Some(old) => {
            env.insert(var.clone(), old);
        }
        None => {
            env.remove(var);
        }
    }
    Some(membership)
}

fn in_substituted_set(
    val: &Value,
    var: &Arc<str>,
    binding: &Expr,
    body: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
    let body = crate::substitution::substitute_expr(body, &[(var.clone(), binding.clone())]);
    in_set_symbolic(val, &body, env, defs)
}

/// `val \in SUBSET whole` for an infinite set `val`.
fn infinite_value_in_powerset(
    val: &Value,
    whole: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
    let before = Enumerations::so_far();
    let set = operand(eval(whole, env, defs))?;
    let exact = !before.added() || truncated(whole, env, defs)?.is_none();
    match (IntegerSet::of(val), IntegerSet::of(&set)) {
        (Some(subset), Some(set)) if exact => Ok(subset.is_subset(&set)),
        _ if val == &set => Ok(true),
        _ => Err(undecided("an inclusion", &format_value(val))),
    }
}

fn in_evaluated_set(
    val: &Value,
    set_expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
    let before = Enumerations::so_far();
    let set = match operand(eval(set_expr, env, defs)) {
        Ok(set) => set,
        Err(error) => {
            return match unbounded(set_expr, env, defs) {
                Ok(Some(_)) => in_truncated_set(val, set_expr, env, defs)?.ok_or(error),
                _ => Err(error),
            };
        }
    };
    if !before.added() {
        return value_contains(&set, val);
    }
    match value_contains(&set, val) {
        Ok(true) => Ok(true),
        missed => match truncated(set_expr, env, defs)? {
            None => missed,
            Some(name) => {
                before.forget_added();
                in_truncated_set(val, set_expr, env, defs)?
                    .map_or_else(|| Err(undecided("a membership", &name)), Ok)
            }
        },
    }
}

/// `val \in set_expr` decided from the parts of an expression whose value is
/// truncated, `None` when they do not decide it (`{e : n \in Nat}`).
fn in_truncated_set(
    val: &Value,
    set_expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Option<bool>> {
    if let Some(next) = stands_for(set_expr, env, defs)? {
        return in_set_symbolic(val, &next, env, defs).map(Some);
    }
    if let Some((body, merged)) = instance_operator(set_expr, env, defs) {
        return in_set_symbolic(val, &body, env, &merged).map(Some);
    }
    let any = |parts: &[Expr], env: &mut Env| -> Result<Option<bool>> {
        for part in parts {
            if in_set_symbolic(val, part, env, defs)? {
                return Ok(Some(true));
            }
        }
        Ok(Some(false))
    };
    match set_expr {
        Expr::Union(l, r) => combine(MembershipOf::Union, val, l, r, env, defs).map(Some),
        Expr::Intersect(l, r) => combine(MembershipOf::Intersect, val, l, r, env, defs).map(Some),
        Expr::SetMinus(l, r) => combine(MembershipOf::SetMinus, val, l, r, env, defs).map(Some),
        Expr::Cartesian(sets) => in_product(val, sets, env, defs).map(Some),
        Expr::BigUnion(sets) => match sets.as_ref() {
            Expr::SetEnum(parts) => any(parts, env),
            Expr::SetMap(var, domain, part) if unbounded(domain, env, defs)?.is_none() => {
                let parts: Vec<Expr> = eval_set(domain, env, defs)?
                    .into_iter()
                    .map(|binding| {
                        crate::substitution::substitute_expr(
                            part,
                            &[(var.clone(), Expr::Lit(binding))],
                        )
                    })
                    .collect();
                any(&parts, env)
            }
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

/// `val \in Op(args)` for a definition `Op` whose body builds a set, tested in
/// the body with the parameters bound to the arguments' values, so the set is not
/// built: `Seq <- LimitedSeq` with `LimitedSeq(S) == UNION {[1..n -> S] : ...}`.
/// `None` when the call is evaluated as a whole instead: an operator argument, a
/// primed parameter, or an argument whose evaluation fails.
fn in_called_set(
    val: &Value,
    name: &str,
    args: &[Expr],
    env: &mut Env,
    defs: &Definitions,
) -> Option<Result<bool>> {
    let (params, body) = defs.get(name)?;
    let builds_set = matches!(
        body.as_ref(),
        Expr::BigUnion(_)
            | Expr::SetFilter(..)
            | Expr::FunctionSet(..)
            | Expr::SeqSet(_)
            | Expr::Powerset(_)
            | Expr::RecordSet(_)
    );
    if !builds_set
        || params.len() != args.len()
        || args
            .iter()
            .any(|arg| super::ast_utils::is_operator_reference(arg, env, defs))
        || super::ast_utils::operator_primes_parameter(params, body, defs)
    {
        return None;
    }
    let values: Vec<Value> = args
        .iter()
        .map(|arg| eval(arg, env, defs))
        .collect::<Result<_>>()
        .ok()?;
    let prevs: Vec<(Arc<str>, Option<Value>)> = params
        .iter()
        .zip(values)
        .map(|(param, value)| (param.clone(), env.insert(param.clone(), value)))
        .collect();
    let membership = in_set_symbolic(val, body, env, defs);
    for (param, prev) in prevs.into_iter().rev() {
        match prev {
            Some(old) => {
                env.insert(param, old);
            }
            None => {
                env.remove(&param);
            }
        }
    }
    Some(membership)
}

/// The elements of the set `expr`; of an infinite set of integers, those within
/// the bound of [`super::bounded_integers`].
pub(crate) fn eval_set(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<BTreeSet<Value>> {
    set_elements(eval(expr, env, defs)?)
}

pub(crate) fn eval_fn(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<BTreeMap<Value, Value>> {
    let v = eval(expr, env, defs)?;
    match v.as_function_map() {
        Some(m) => Ok(m),
        None => Err(EvalError::TypeMismatch {
            expected: "Fn",
            got: v,
            context: None,
            span: None,
        }),
    }
}

pub(crate) fn eval_record(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Arc<BTreeMap<Arc<str>, Value>>> {
    match eval(expr, env, defs)? {
        Value::Record(r) => Ok(r),
        other => Err(EvalError::TypeMismatch {
            expected: "Record",
            got: other,
            context: None,
            span: None,
        }),
    }
}

pub(crate) fn fn_as_tuple(f: &BTreeMap<Value, Value>) -> Option<Vec<Value>> {
    let n = f.len();
    let mut result = Vec::with_capacity(n);
    for i in 1..=n {
        let v = f.get(&Value::Int(i as i64))?;
        result.push(v.clone());
    }
    Some(result)
}

pub(crate) fn eval_tuple(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Vec<Value>> {
    match eval(expr, env, defs)? {
        Value::Tuple(t) => Ok(Arc::unwrap_or_clone(t)),
        Value::Fn(f) => fn_as_tuple(&f).ok_or(EvalError::TypeMismatch {
            expected: "Tuple",
            got: Value::Fn(f),
            context: None,
            span: None,
        }),
        other => Err(EvalError::TypeMismatch {
            expected: "Tuple",
            got: other,
            context: None,
            span: None,
        }),
    }
}

pub(crate) fn subseq_range(start: i64, end: i64, len: usize) -> Result<std::ops::Range<usize>> {
    if start > end {
        return Ok(0..0);
    }
    let domain = 1..=len as i64;
    match (domain.contains(&start), domain.contains(&end)) {
        (true, true) => Ok((start - 1) as usize..end as usize),
        (false, _) => Err(EvalError::domain_error(format!(
            "SubSeq start {start} not in the sequence's domain 1..{len}"
        ))),
        (true, false) => Err(EvalError::domain_error(format!(
            "SubSeq end {end} not in the sequence's domain 1..{len}"
        ))),
    }
}

pub(crate) enum Sequence {
    Str(Arc<str>),
    Tuple(Arc<Vec<Value>>),
}

impl Sequence {
    pub(crate) fn from_value(value: Value) -> Result<Self> {
        match value {
            Value::Str(s) => Ok(Sequence::Str(s)),
            Value::Tuple(t) => Ok(Sequence::Tuple(t)),
            Value::Fn(f) => match fn_as_tuple(&f) {
                Some(elements) => Ok(Sequence::Tuple(Arc::new(elements))),
                None => Err(EvalError::TypeMismatch {
                    expected: "Tuple or Str",
                    got: Value::Fn(f),
                    context: None,
                    span: None,
                }),
            },
            other => Err(EvalError::TypeMismatch {
                expected: "Tuple or Str",
                got: other,
                context: None,
                span: None,
            }),
        }
    }

    pub(crate) fn len(&self) -> usize {
        match self {
            Sequence::Str(s) => s.encode_utf16().count(),
            Sequence::Tuple(t) => t.len(),
        }
    }

    pub(crate) fn slice(&self, range: std::ops::Range<usize>) -> Value {
        match self {
            Sequence::Str(s) => Value::Str(Arc::from(utf16_substring(s, range))),
            Sequence::Tuple(t) => Value::tuple(t[range].to_vec()),
        }
    }
}

fn utf16_substring(s: &str, range: std::ops::Range<usize>) -> String {
    let mut substring = String::new();
    let mut unit = 0;
    for c in s.chars() {
        let start = unit;
        unit += c.len_utf16();
        if unit <= range.start {
            continue;
        }
        if start >= range.end {
            break;
        }
        if start >= range.start && unit <= range.end {
            substring.push(c);
        } else {
            substring.push(char::REPLACEMENT_CHARACTER);
        }
    }
    substring
}

pub(crate) fn cartesian_product_records(
    fields: &[(Arc<str>, Vec<Value>)],
) -> Vec<BTreeMap<Arc<str>, Value>> {
    if fields.is_empty() {
        return vec![BTreeMap::new()];
    }
    let (name, values) = &fields[0];
    let rest = cartesian_product_records(&fields[1..]);
    let mut result = Vec::new();
    for v in values {
        for rec in &rest {
            let mut new_rec = rec.clone();
            new_rec.insert(name.clone(), v.clone());
            result.push(new_rec);
        }
    }
    result
}

pub(crate) fn get_nested(base: &Value, keys: &[Value]) -> Result<Value> {
    if keys.is_empty() {
        return Ok(base.clone());
    }
    match (base, &keys[0]) {
        (Value::Record(rec), Value::Str(field)) => {
            let v = rec
                .get(field)
                .ok_or_else(|| EvalError::domain_error(format!("field '{}' not found", field)))?;
            get_nested(v, &keys[1..])
        }
        (Value::Fn(f), key) => {
            let v = f.get(key).ok_or_else(|| {
                EvalError::domain_error(format!("key {} not in function domain", format_value(key)))
            })?;
            get_nested(v, &keys[1..])
        }
        (Value::Tuple(t), Value::Int(idx)) => {
            let v = tuple_element(t, *idx)?;
            get_nested(v, &keys[1..])
        }
        _ => Err(EvalError::domain_error("cannot access into this value")),
    }
}

fn tuple_index(len: usize, idx: i64) -> Result<usize> {
    if idx < 1 || idx as usize > len {
        return Err(EvalError::domain_error(format!(
            "sequence index {} out of bounds (sequence has {} elements)",
            idx, len
        )));
    }
    Ok((idx - 1) as usize)
}

fn tuple_element(t: &[Value], idx: i64) -> Result<&Value> {
    Ok(&t[tuple_index(t.len(), idx)?])
}

pub(crate) fn update_nested_value(base: &Value, keys: &[Value], val: Value) -> Result<Value> {
    if keys.is_empty() {
        return Ok(val);
    }
    match base {
        Value::Fn(f) => {
            let mut m = (**f).clone();
            let inner = if keys.len() == 1 {
                val
            } else {
                let prev = m.get(&keys[0]).ok_or_else(|| {
                    EvalError::domain_error(format!(
                        "key {} not in function domain",
                        format_value(&keys[0])
                    ))
                })?;
                update_nested_value(prev, &keys[1..], val)?
            };
            m.insert(keys[0].clone(), inner);
            Ok(Value::func(m))
        }
        Value::Record(rec) => {
            let Value::Str(field) = &keys[0] else {
                return Err(EvalError::domain_error(format!(
                    "expected string key for record field, got {}",
                    format_value(&keys[0])
                )));
            };
            let mut m = (**rec).clone();
            let inner = if keys.len() == 1 {
                val
            } else {
                let prev = m.get(field).ok_or_else(|| {
                    EvalError::domain_error(format!("field '{}' not found in record", field))
                })?;
                update_nested_value(prev, &keys[1..], val)?
            };
            m.insert(field.clone(), inner);
            Ok(Value::record(m))
        }
        Value::Tuple(t) => {
            let Value::Int(idx) = &keys[0] else {
                return Err(EvalError::domain_error(format!(
                    "expected integer index for sequence, got {}",
                    format_value(&keys[0])
                )));
            };
            let mut v = (**t).clone();
            let pos = tuple_index(v.len(), *idx)?;
            v[pos] = if keys.len() == 1 {
                val
            } else {
                update_nested_value(&v[pos], &keys[1..], val)?
            };
            Ok(Value::tuple(v))
        }
        _ => Err(EvalError::TypeMismatch {
            expected: "Fn, Record or Tuple",
            got: base.clone(),
            context: Some("nested EXCEPT update"),
            span: None,
        }),
    }
}
