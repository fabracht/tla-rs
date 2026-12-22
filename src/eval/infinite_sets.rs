//! Sets built from an infinite set that a value cannot hold.
//!
//! The value of `Nat \ {0}` is exact, but `{n \in Nat : P}`, `{e : n \in Nat}` or
//! `[D -> Nat]` is built from the elements of `Nat` within the bound of
//! [`super::bounded_integers`], so its value is truncated: each element is in the
//! set, and others may be missing. A question about such a set is answered here
//! from its expression, or is an error naming the infinite set, never from the
//! truncated value alone.
//!
//! These functions evaluate parts of the expression again, so a caller asks only
//! once [`Enumerations`] shows
//! that an evaluation enumerated an infinite set.

use std::sync::Arc;

use super::bounded_integers::{Enumerations, is_infinite, set_elements};
use super::core::{STACK_GROWTH, STACK_RED_ZONE, eval, unenumerated_domain};
use super::error::{EvalError, Result};
use super::global_state::{PARAMETERIZED_INSTANCES, RESOLVED_INSTANCES};
use super::helpers::{eval_bool, eval_set, in_set_symbolic};
use super::recursive::function_definition;
use super::{Definitions, ast_utils};
use crate::ast::{Env, Expr, Value, instance_key};
use crate::checker::format_value;
use crate::integer_set::IntegerSet;
use crate::substitution::substitute_expr;

/// The error for `question`, which only every element of `infinite` could answer.
pub(crate) fn undecided(question: &str, infinite: &str) -> EvalError {
    EvalError::domain_error(format!(
        "cannot decide {question}: that needs every element of the infinite set {infinite}"
    ))
}

/// The value of `expr` as an element, component, field, function value or variable.
pub(crate) fn eval_component(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    let before = Enumerations::so_far();
    let value = eval(expr, env, defs)?;
    component(value, expr, before, env, defs)
}

/// The `value` of `expr`, evaluated since `before`, to be held in a variable,
/// set, tuple, record or function: an error when it is a truncated set, as what holds it no
/// longer has the expression that shows it.
pub(crate) fn component(
    value: Value,
    expr: &Expr,
    before: Enumerations,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    if before.added()
        && matches!(value, Value::Set(_))
        && let Some(name) = truncated(expr, env, defs)?
    {
        before.forget_added();
        return Err(EvalError::domain_error(format!(
            "cannot hold a set built from the infinite set {name} in a variable, set, tuple, \
             record or function: its elements are enumerated only within a bound"
        )));
    }
    Ok(value)
}

/// The expression `expr` stands for: the body of a definition or call, the branch
/// an `IF` or `CASE` takes, the body of a `LET`, or the domain of a function that
/// is not enumerated. `None` when `expr` is none of these.
pub(crate) fn stands_for(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Option<Expr>> {
    let body_of = |name: &Arc<str>, args: &[Expr]| {
        defs.get(name)
            .filter(|(params, body)| {
                params.len() == args.len() && !matches!(body.as_ref(), Expr::FnDef(..))
            })
            .map(|(params, body)| {
                let subs: Vec<_> = params.iter().cloned().zip(args.iter().cloned()).collect();
                substitute_expr(body, &subs)
            })
    };
    Ok(match expr {
        Expr::Var(name) if env.contains_key(name) => {
            super::global_state::substituted_constant(name)
                .and_then(|definition| body_of(&definition, &[]))
        }
        Expr::Var(name) => body_of(name, &[]),
        Expr::FnCall(name, args) => body_of(name, args),
        Expr::CustomOp(name, left, right) => {
            body_of(name, &[left.as_ref().clone(), right.as_ref().clone()])
        }
        Expr::If(condition, then, otherwise) => {
            let taken = if eval_bool(condition, env, defs)? {
                then
            } else {
                otherwise
            };
            Some(taken.as_ref().clone())
        }
        Expr::Case(branches) => {
            for (condition, branch) in branches {
                if eval_bool(condition, env, defs)? {
                    return Ok(Some(branch.clone()));
                }
            }
            None
        }
        Expr::Let(var, binding, body)
            if ast_utils::parameterized_let_op(binding).is_none()
                && !matches!(binding.as_ref(), Expr::FnDef(..)) =>
        {
            Some(substitute_expr(
                body,
                &[(var.clone(), binding.as_ref().clone())],
            ))
        }
        Expr::LabeledAction(_, inner) | Expr::TLCEval(inner) => Some(inner.as_ref().clone()),
        Expr::Domain(function) => unenumerated_domain(function, env, defs)?.cloned(),
        _ => None,
    })
}

/// The body of the operator that `call` names in an instance, with its arguments
/// and those of the instance substituted, and the definitions it is evaluated
/// with. `None` when `call` is not such a call or its evaluation is an error.
pub(crate) fn instance_operator(
    call: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Option<(Expr, Definitions)> {
    let Expr::QualifiedCall(instance, op, args) = call else {
        return None;
    };
    let called = |alias: &str, op: &str, instance_defs: &Definitions| {
        let (params, body) = instance_defs.get(op)?;
        (params.len() == args.len()).then(|| {
            let subs: Vec<_> = params.iter().cloned().zip(args.iter().cloned()).collect();
            (
                substitute_expr(body, &subs),
                super::with_instance_definitions(defs, alias, instance_defs),
            )
        })
    };
    match instance.as_ref() {
        Expr::Var(alias) => {
            RESOLVED_INSTANCES.with(|instances| called(alias, op, instances.borrow().get(alias)?))
        }
        Expr::FnCall(alias, instance_args) => {
            let template = PARAMETERIZED_INSTANCES
                .with(|instances| instances.borrow().get(alias).cloned())
                .filter(|template| template.params.len() == instance_args.len())?;
            let vars = super::global_state::state_vars_in_scope();
            let instance_args =
                super::instance_arguments(instance_args, env, defs, vars.as_deref());
            let instance_defs =
                super::resolve_parameterized_defs_symbolic(&template, instance_args);
            called(alias, &instance_key(alias, op), &instance_defs)
        }
        _ => None,
    }
}

/// The infinite set whose elements within the bound make up the value of `expr`,
/// which is then truncated, or `None` when the value is exact.
pub(crate) fn truncated(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Option<String>> {
    stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || {
        truncated_node(expr, env, defs)
    })
}

fn truncated_node(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Option<String>> {
    if let Some(next) = stands_for(expr, env, defs)? {
        return truncated(&next, env, defs);
    }
    if let Some((body, merged)) = instance_operator(expr, env, defs) {
        return truncated(&body, env, &merged);
    }
    match expr {
        Expr::SeqSet(_) => Ok(Some("Seq(S)".to_string())),
        Expr::SetFilter(_, domain, _)
        | Expr::SetMap(_, domain, _)
        | Expr::Powerset(domain)
        | Expr::FnDef(_, domain, _) => unbounded(domain, env, defs),
        Expr::Union(l, r) => first_truncated([l.as_ref(), r.as_ref()], env, defs),
        Expr::Intersect(l, r) => match (unbounded(l, env, defs)?, unbounded(r, env, defs)?) {
            (Some(_), Some(_)) => first_truncated([l.as_ref(), r.as_ref()], env, defs),
            _ => Ok(None),
        },
        Expr::SetMinus(l, r) => {
            if let Some(name) = truncated(l, env, defs)? {
                return Ok(Some(name));
            }
            match (unbounded(l, env, defs)?, unbounded(r, env, defs)?) {
                (Some(_), Some(_)) => truncated(r, env, defs),
                _ => Ok(None),
            }
        }
        Expr::Cartesian(sets) => product_truncated(sets, env, defs),
        Expr::RecordSet(fields) => {
            let sets: Vec<&Expr> = fields.iter().map(|(_, set)| set).collect();
            product_truncated(sets, env, defs)
        }
        Expr::FunctionSet(domain, codomain) => {
            if let Some(name) = unbounded(domain, env, defs)? {
                let exact =
                    is_empty(codomain, env, defs)? && !eval_set(domain, env, defs)?.is_empty();
                return Ok((!exact).then_some(name));
            }
            match unbounded(codomain, env, defs)? {
                Some(name) => Ok((!is_empty(domain, env, defs)?).then_some(name)),
                None => Ok(None),
            }
        }
        Expr::BigUnion(sets) => match &reached(sets, env, defs)? {
            Expr::SetEnum(parts) => first_truncated(parts, env, defs),
            Expr::SetMap(var, domain, part) => {
                if let Some(name) = unbounded(domain, env, defs)? {
                    return Ok(Some(name));
                }
                for binding in eval_set(domain, env, defs)? {
                    let part = substitute_expr(part, &[(var.clone(), Expr::Lit(binding))]);
                    if let Some(name) = truncated(&part, env, defs)? {
                        return Ok(Some(name));
                    }
                }
                Ok(None)
            }
            other => truncated(other, env, defs),
        },
        Expr::Var(name) if !env.contains_key(name) => match function_definition(name, defs) {
            Some(definition) => unbounded(definition.domain, env, defs),
            None => Ok(None),
        },
        _ => Ok(None),
    }
}

/// `expr` with what it stands for ([`stands_for`]) followed to the end.
fn reached(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Expr> {
    let mut reached = expr.clone();
    while let Some(next) = stands_for(&reached, env, defs)? {
        reached = next;
    }
    Ok(reached)
}

fn first_truncated<'a>(
    parts: impl IntoIterator<Item = &'a Expr>,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Option<String>> {
    for part in parts {
        if let Some(name) = truncated(part, env, defs)? {
            return Ok(Some(name));
        }
    }
    Ok(None)
}

fn product_truncated<'a>(
    sets: impl IntoIterator<Item = &'a Expr> + Clone,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Option<String>> {
    let mut infinite = None;
    for set in sets.clone() {
        if infinite.is_none() {
            infinite = unbounded(set, env, defs)?;
        }
    }
    if infinite.is_none() {
        return Ok(None);
    }
    for set in sets {
        if is_empty(set, env, defs)? {
            return Ok(None);
        }
    }
    Ok(infinite)
}

/// Whether `set` is the empty set and not the empty part of a truncated one.
fn is_empty(set: &Expr, env: &mut Env, defs: &Definitions) -> Result<bool> {
    if truncated(set, env, defs)?.is_some() {
        return Ok(false);
    }
    Ok(matches!(eval(set, env, defs)?, Value::Set(elements) if elements.is_empty()))
}

/// The infinite set `expr` is or is built from by enumerating it, or `None` when
/// `expr` is a finite set whose value is exact.
pub(crate) fn unbounded(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Option<String>> {
    if let Some(name) = truncated(expr, env, defs)? {
        return Ok(Some(name));
    }
    let value = eval(expr, env, defs)?;
    Ok(is_infinite(&value).then(|| format_value(&value)))
}

/// The number of elements of the set `expr` as far as its parts decide it, `None`
/// when they do not: there is one function into a set of one element, whatever the
/// domain, and other sets of functions are counted from the sizes of both.
pub(crate) fn size(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Option<i64>> {
    if truncated(expr, env, defs)?.is_none() {
        return Ok(match eval(expr, env, defs)? {
            Value::Set(elements) => i64::try_from(elements.len()).ok(),
            _ => None,
        });
    }
    let Expr::FunctionSet(domain, range) = reached(expr, env, defs)? else {
        return Ok(None);
    };
    match size(&range, env, defs)? {
        Some(1) => Ok(Some(1)),
        Some(range) => Ok(size(&domain, env, defs)?
            .and_then(|domain| u32::try_from(domain).ok())
            .and_then(|domain| range.checked_pow(domain))),
        None => Ok(None),
    }
}

/// The set `expr` is when its value is exact.
fn exact(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<Option<IntegerSet>> {
    if truncated(expr, env, defs)?.is_some() {
        return Ok(None);
    }
    Ok(IntegerSet::of(&eval(expr, env, defs)?))
}

/// `left \subseteq right` as far as the expressions decide it: exactly for sets of
/// integers and finite sets, and TRUE where the operators are monotonic (`{n \in S
/// : P}` is in what `S` is in, `Seq(S)` in `Seq(T)` when `S` is in `T`).
fn included(left: &Expr, right: &Expr, env: &mut Env, defs: &Definitions) -> Result<Option<bool>> {
    if left == right {
        return Ok(Some(true));
    }
    if let (Some(l), Some(r)) = (exact(left, env, defs)?, exact(right, env, defs)?) {
        return Ok(Some(l.is_subset(&r)));
    }
    if let Some(next) = stands_for(left, env, defs)? {
        return included(&next, right, env, defs);
    }
    if let Some(next) = stands_for(right, env, defs)? {
        return included(left, &next, env, defs);
    }
    let proven = |l: &Expr, r: &Expr, env: &mut Env| -> Result<bool> {
        Ok(included(l, r, env, defs)? == Some(true))
    };
    let holds = match (left, right) {
        (Expr::Powerset(l), Expr::Powerset(r)) | (Expr::SeqSet(l), Expr::SeqSet(r)) => {
            proven(l, r, env)?
        }
        (Expr::FunctionSet(ld, lc), Expr::FunctionSet(rd, rc)) => {
            proven(ld, rd, env)? && proven(rd, ld, env)? && proven(lc, rc, env)?
        }
        (Expr::Cartesian(l), Expr::Cartesian(r)) if l.len() == r.len() => l
            .iter()
            .zip(r)
            .try_fold(true, |all, (l, r)| Ok(all && proven(l, r, env)?))?,
        (Expr::RecordSet(l), Expr::RecordSet(r)) if l.len() == r.len() => {
            l.iter().try_fold(true, |all, (name, l)| {
                let field = r.iter().find(|(other, _)| other == name);
                Ok(all
                    && match field {
                        Some((_, r)) => proven(l, r, env)?,
                        None => false,
                    })
            })?
        }
        _ => false,
    };
    let holds = holds
        || match left {
            Expr::SetFilter(_, whole, _) | Expr::SetMinus(whole, _) => proven(whole, right, env)?,
            Expr::Intersect(a, b) => proven(a, right, env)? || proven(b, right, env)?,
            Expr::Union(a, b) => proven(a, right, env)? && proven(b, right, env)?,
            _ => false,
        }
        || match right {
            Expr::Union(a, b) => proven(left, a, env)? || proven(left, b, env)?,
            _ => false,
        };
    Ok(holds.then_some(true))
}

/// `left \subseteq right` where `left` is infinite or its value truncated.
pub(crate) fn infinite_subset(
    left: &Expr,
    right: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
    if let Some(decided) = included(left, right, env, defs)? {
        return Ok(decided);
    }
    for element in eval_set(left, env, defs)? {
        if !in_set_symbolic(&element, right, env, defs)? {
            return Ok(false);
        }
    }
    let infinite = unbounded(left, env, defs)?.unwrap_or_default();
    Err(undecided("an inclusion", &infinite))
}

/// `left = right` where the evaluation of one of them, to `lv` and `rv`,
/// enumerated an infinite set; `None` when comparing the values decides. A function
/// over a truncated domain differs from one over a finite domain.
pub(crate) fn truncated_equality(
    (left, lv): (&Expr, &Value),
    (right, rv): (&Expr, &Value),
    env: &mut Env,
    defs: &Definitions,
) -> Result<Option<bool>> {
    let infinite = (truncated(left, env, defs)?, truncated(right, env, defs)?);
    let both = infinite.0.is_some() && infinite.1.is_some();
    let Some(name) = infinite.0.or(infinite.1) else {
        return Ok(None);
    };
    let is_set = |value: &Value| matches!(value, Value::Set(_)) || is_infinite(value);
    match (is_set(lv), is_set(rv)) {
        (true, true) => {
            if included(left, right, env, defs)? == Some(true)
                && included(right, left, env, defs)? == Some(true)
            {
                return Ok(Some(true));
            }
            for (elements, other) in [(lv, right), (rv, left)] {
                for element in set_elements(elements.clone())? {
                    if !in_set_symbolic(&element, other, env, defs)? {
                        return Ok(Some(false));
                    }
                }
            }
        }
        (false, false) if lv.is_function() && rv.is_function() && !(both && lv == rv) => {
            return Ok(Some(false));
        }
        (false, false) if lv == rv => {}
        _ => return Ok(None),
    }
    Err(undecided("an equality", &name))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn holds(source: &str) -> std::result::Result<bool, String> {
        let mut env = Env::new();
        crate::stdlib::load_builtins(&mut env);
        crate::stdlib::load_module("Integers", &mut env);
        let expr = crate::parser::parse_expr(source).expect("an expression");
        match eval(&expr, &mut env, &Definitions::new()) {
            Ok(Value::Bool(value)) => Ok(value),
            Ok(other) => panic!("{source} is not a boolean: {other:?}"),
            Err(error) => Err(error.to_string()),
        }
    }

    #[test]
    fn sets_of_integers_are_compared_as_the_infinite_sets_they_are() {
        for (source, expected) in [
            (r"Nat = 0..100", false),
            (r"0..100 # Nat", true),
            (r"<<Nat>> = <<0..100>>", false),
            (r"Nat \in {0..100}", false),
            (r"Nat \subseteq 0..100", false),
            (r"Nat \subseteq Int", true),
            (r"Int \subseteq Nat", false),
            (r"Nat \in SUBSET Int", true),
            (r"Int \in SUBSET Nat", false),
            (r"Nat \cup {1000} = Nat", true),
            (r"Nat \cup {-1} = -1..100", false),
            (r"Nat \ (0..95) = 96..100", false),
            (r"Nat \cup (Int \ Nat) = Int", true),
            (r"1000 \in UNION {Nat, {1}}", true),
            (r"IsFiniteSet(Nat \ {0})", false),
            (r"STRING \subseteq STRING", true),
        ] {
            assert_eq!(holds(source), Ok(expected), "{source}");
        }
    }

    #[test]
    fn inclusion_of_a_set_that_is_not_enumerated_follows_from_its_operators() {
        for (source, expected) in [
            (r"{n \in Nat : n > 5} \subseteq Int", true),
            (r"{n \in Int : n > -5} \subseteq Nat", false),
            (r"Nat \X Nat \subseteq Int \X Int", true),
            (r"[{1} -> Nat] \subseteq [{1} -> Int]", true),
            (r"[a : Nat] \subseteq [a : Int]", true),
            (r"Seq(Nat) \subseteq Seq(Int)", true),
            (r"SUBSET Nat \subseteq SUBSET Int", true),
            (r"{n \in Nat : n > 5} \in SUBSET Nat", true),
            (r"Nat \X {} = {}", true),
        ] {
            assert_eq!(holds(source), Ok(expected), "{source}");
        }
    }

    #[test]
    fn a_set_of_functions_into_one_element_has_one_element() {
        for (source, expected) in [
            (r"Cardinality([Nat -> {1}]) = 1", Ok(true)),
            (r"Cardinality([Nat -> SUBSET {}]) = 1", Ok(true)),
            (r"Cardinality([Nat -> {}]) = 0", Ok(true)),
            (r"Cardinality([[Nat -> {1}] -> {2, 3}]) = 2", Ok(true)),
            (r"IsFiniteSet([Nat -> [Nat -> {1}]])", Ok(true)),
        ] {
            assert_eq!(holds(source), expected, "{source}");
        }
        let undecided = r"Cardinality([{n \in Nat : n > 1000} -> {}]) = 0";
        assert!(holds(undecided).is_err());
    }

    #[test]
    fn sets_built_the_same_way_are_equal() {
        for source in [
            r"[{1} -> Nat] = [{1} -> Nat]",
            r"[Nat -> {1}] = [Nat -> {1}]",
            r"[a : Nat, b : {1}] = [a : Nat, b : {1}]",
            r"Nat \X {1} = (Int \cap Nat) \X {1}",
            r"{n \in Nat : n > 5} = {n \in Nat : n > 5}",
            r"Nat \X {1} # Int \X {1}",
        ] {
            assert_eq!(holds(source), Ok(true), "{source}");
        }
    }

    #[test]
    fn a_question_that_needs_every_element_is_an_error() {
        for source in [
            r"{n \in Nat : n > 5} = 6..100",
            r"{n \in Nat : n > 5} # 6..100",
            r"{{n \in Nat : n > 5}} = {6..100}",
            r"{n \in Nat : n > 5} \subseteq 0..100",
            r"{n \in Nat : n > 5} \in SUBSET (0..100)",
            r"{n \in Nat : n > 5} \in {6..100}",
            r"Nat \ {n \in Nat : n > 5} = 0..5",
            r"Nat \X {1} = (0..100) \X {1}",
            r"1000 \in {n + 0 : n \in Nat}",
            r"[n \in 0..100 |-> 0] \in [Nat -> {0}]",
            r"Cardinality(Nat) = 101",
            r"Cardinality({n \in Nat : n > 5}) = 95",
            r"IsFiniteSet({n \in Nat : n > 5})",
        ] {
            let error = holds(source).expect_err(source);
            assert!(error.contains("infinite set Nat"), "{source}: {error}");
        }
    }

    #[test]
    fn a_truncated_set_is_not_held_in_another_value() {
        for source in [
            r"1000 \in <<{n \in Nat : n > 5}>>[1]",
            r"1000 \in [a |-> {n \in Nat : n > 5}].a",
            r"1000 \in [i \in {1} |-> {n \in Nat : n > i}][1]",
            r"1000 \in (1 :> {n \in Nat : n > 5})[1]",
            r"1000 \in [[i \in {1} |-> {1}] EXCEPT ![1] = {n \in Nat : n > 5}][1]",
            r"\A S \in {{n \in Nat : n > 5}} : 1000 \in S",
            r"\A S \in {{n \in Nat : n > i} : i \in {5}} : 1000 \in S",
        ] {
            let error = holds(source).expect_err(source);
            assert!(error.contains("cannot hold a set"), "{source}: {error}");
        }
        assert_eq!(holds(r"1000 \in <<Nat>>[1]"), Ok(true));
    }

    #[test]
    fn a_difference_within_the_bound_decides() {
        for (source, expected) in [
            (r"{n \in Nat : n > 5} = 0..100", false),
            (r"{n \in Nat : n > 5} \subseteq 0..50", false),
            (r"{n \in Nat : n > 5} = {n \in Nat : n > 6}", false),
            (r"5 \in {n + 0 : n \in Nat}", true),
            (r"[n \in 0..5 |-> 0] \in [Nat -> {0}]", false),
            (r"[n \in Nat |-> 0] = [n \in 0..100 |-> 0]", false),
        ] {
            assert_eq!(holds(source), Ok(expected), "{source}");
        }
    }
}
