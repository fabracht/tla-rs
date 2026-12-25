use super::Definitions;
use super::bounded_integers::Listing;
use super::compare::{
    MembersKind, every_part_contained, not_a_member_kind, not_in_interval, operand, set_contains,
    set_values_equal, value_contains,
};
use super::constant_expressions::{constant_value, in_constant_filter, known_in_filter};
use super::core::{eval, with_written_domain, written_domain};
use super::error::{EvalError, Result};
use super::infinite_sets::{
    apply, elements, function_not_enumerable, in_functions, in_product, is_infinite,
    is_listed_within_bound, is_subset, listed, not_a_member_or_undecided, sets_equal, updated,
};
use crate::ast::{AsFunction, Env, Expr, Value};
use crate::checker::format_value;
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
        Value::LazyFn(function) => apply(&function, key),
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
    match val.as_function() {
        AsFunction::Listed(entries) => {
            let val_domain = Arc::new(entries.keys().cloned().collect());
            if !is_function_domain(&val_domain, domain_expr, env, defs)? {
                return Ok(false);
            }
            let codomain = operand(TestedSet::new(codomain_expr, env, defs))?;
            every_part_contained(entries.values().map(|v| codomain.contains(v, env, defs)))
        }
        AsFunction::Unlisted(_) => {
            let domain = operand(eval(domain_expr, env, defs))?;
            let codomain = operand(eval(codomain_expr, env, defs))?;
            in_functions(val, &domain, &codomain)
        }
        AsFunction::NotAFunction => match val {
            Value::Model(_) => Ok(false),
            _ => Err(not_a_member_kind(val, MembersKind::Functions)),
        },
    }
}

/// Whether the domain `val_domain` of a function value is the set `expr`.
fn is_function_domain(
    val_domain: &Arc<BTreeSet<Value>>,
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
    match operand(eval(expr, env, defs))? {
        Value::Set(domain) => set_values_equal(val_domain, &domain),
        domain => sets_equal(&Value::Set(val_domain.clone()), &domain),
    }
}

pub(crate) fn is_structural_set_expr(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Powerset(_) | Expr::FunctionSet(_, _) | Expr::SeqSet(_) | Expr::RecordSet(_)
    )
}

/// Whether membership in the set `expr` is decided from its expression, without
/// evaluating the set.
pub(crate) fn is_symbolic_set_expr(expr: &Expr, env: &Env, defs: &Definitions) -> bool {
    is_symbolic_through(expr, env, defs, &mut BTreeMap::new())
}

/// [`is_symbolic_set_expr`], with the answers for the definitions entered so far. A
/// definition that is reached again while its own answer is sought counts as not
/// symbolic, so a recursive one is walked once.
fn is_symbolic_through(
    expr: &Expr,
    env: &Env,
    defs: &Definitions,
    entered: &mut BTreeMap<Arc<str>, bool>,
) -> bool {
    match expr {
        Expr::Any => true,
        e if is_structural_set_expr(e) => true,
        Expr::Union(l, r) | Expr::Intersect(l, r) | Expr::SetMinus(l, r) | Expr::If(_, l, r) => {
            is_symbolic_through(l, env, defs, entered) || is_symbolic_through(r, env, defs, entered)
        }
        Expr::Cartesian(sets) => sets
            .iter()
            .any(|set| is_symbolic_through(set, env, defs, entered)),
        Expr::Var(name) => match (env.get(name), defs.get(name)) {
            (Some(value), _) => is_infinite(value),
            (None, Some((params, body))) if params.is_empty() => {
                if let Some(symbolic) = entered.get(name) {
                    return *symbolic;
                }
                entered.insert(name.clone(), false);
                let symbolic = is_symbolic_through(body, env, defs, entered);
                entered.insert(name.clone(), symbolic);
                symbolic
            }
            _ => false,
        },
        Expr::Lit(value) => is_infinite(value),
        Expr::SetFilter(_, domain, _) => is_lazy_filter_domain(domain, env, defs, entered),
        Expr::Domain(function) => {
            let Some((name, domain)) = written_domain(function, env, defs) else {
                return false;
            };
            let Some(entry) = name.map(|name| Arc::from(format!("DOMAIN {name}"))) else {
                return is_symbolic_through(domain, env, defs, entered);
            };
            if let Some(symbolic) = entered.get(&entry) {
                return *symbolic;
            }
            entered.insert(entry.clone(), false);
            let symbolic = is_symbolic_through(domain, env, defs, entered);
            entered.insert(entry, symbolic);
            symbolic
        }
        _ => false,
    }
}

fn set_op_is_symbolic(l: &Expr, r: &Expr, env: &Env, defs: &Definitions) -> bool {
    is_symbolic_set_expr(l, env, defs) || is_symbolic_set_expr(r, env, defs)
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
        Expr::Var(_) => !is_listed_within_bound(&eval(expr, env, defs)?),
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
        match resolved(expr, env, defs)? {
            TestedSet::Built(Value::Set(s)) => Ok(ResolvedDomain::Concrete(s)),
            TestedSet::Built(set) => Ok(ResolvedDomain::Infinite(set)),
            TestedSet::Reduced(_) | TestedSet::Written(_) => Ok(ResolvedDomain::Symbolic),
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

/// The set `expr` for repeated membership tests, built unless its expression decides them.
fn resolved<'a>(expr: &'a Expr, env: &mut Env, defs: &'a Definitions) -> Result<TestedSet<'a>> {
    if is_symbolic_set_expr(expr, env, defs) {
        return TestedSet::new(expr, env, defs);
    }
    match eval(expr, env, defs)? {
        set if matches!(set, Value::Set(_)) || is_infinite(&set) => Ok(TestedSet::Built(set)),
        other => Err(EvalError::type_mismatch("Set", other)),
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
    let left = operand_membership(|| in_set_symbolic(val, left, env, defs))?;
    let right = operand_membership(|| in_set_symbolic(val, right, env, defs))?;
    Ok((left, right))
}

/// The answer of `member` for one operand, as [`membership_in_both`] returns it.
fn operand_membership(member: impl FnOnce() -> Result<bool>) -> Result<Result<bool>> {
    let before = super::compare::operand_errors();
    match member() {
        Err(error)
            if super::compare::operand_errors() != before || !is_membership_error(&error) =>
        {
            Err(error)
        }
        kept => Ok(kept),
    }
}

#[derive(Clone, Copy)]
pub(crate) enum MembershipOf {
    Union,
    Intersect,
    SetMinus,
}

/// Whether `error` says that one set does not tell whether a value is its element,
/// which the other operand of `\cup`, `\cap` or `\` may still settle.
pub(crate) fn is_membership_error(error: &EvalError) -> bool {
    matches!(
        error,
        EvalError::Incomparable { .. } | EvalError::Undecided { .. }
    )
}

/// The memberships of a value in both operands combined as the operator `of` does.
/// When the other operand does not decide, a value TLC cannot compare with the
/// elements of one operand, or whose membership in it is undecided, is an error.
pub(crate) fn combine(of: MembershipOf, left: Result<bool>, right: Result<bool>) -> Result<bool> {
    match (of, (left, right)) {
        (MembershipOf::Union, (Ok(true), _) | (_, Ok(true))) => Ok(true),
        (MembershipOf::Intersect, (Ok(false), _) | (_, Ok(false))) => Ok(false),
        (MembershipOf::SetMinus, (Ok(false), _) | (_, Ok(true))) => Ok(false),
        (_, (Err(undecided @ EvalError::Undecided { .. }), _))
        | (_, (_, Err(undecided @ EvalError::Undecided { .. }))) => Err(undecided),
        (MembershipOf::Union, (Ok(false), Ok(false))) => Ok(false),
        (MembershipOf::Intersect, (Ok(true), Ok(true))) => Ok(true),
        (MembershipOf::SetMinus, (Ok(true), Ok(false))) => Ok(true),
        (_, (Err(incomparable), _) | (_, Err(incomparable))) => Err(incomparable),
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
            let bindings = match eval(domain, env, defs) {
                Ok(Value::Set(bindings)) => Arc::unwrap_or_clone(bindings),
                Ok(_) => return None,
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
fn is_lazy_filter_domain(
    domain: &Expr,
    env: &Env,
    defs: &Definitions,
    entered: &mut BTreeMap<Arc<str>, bool>,
) -> bool {
    let mut through = |name: &Arc<str>, written: &Expr| {
        let entry: Arc<str> = format!("filter {name}").into();
        if let Some(lazy) = entered.get(&entry) {
            return *lazy;
        }
        entered.insert(entry.clone(), false);
        let lazy = is_lazy_filter_domain(written, env, defs, entered);
        entered.insert(entry, lazy);
        lazy
    };
    match domain {
        Expr::Intersect(left, right) => {
            is_lazy_filter_domain(left, env, defs, entered)
                && is_lazy_filter_domain(right, env, defs, entered)
        }
        Expr::SetMinus(left, _) => is_lazy_filter_domain(left, env, defs, entered),
        Expr::If(_, then, otherwise) => {
            is_lazy_filter_domain(then, env, defs, entered)
                || is_lazy_filter_domain(otherwise, env, defs, entered)
        }
        Expr::Cartesian(_) => true,
        Expr::Var(name) if !env.contains_key(name) => match defs.get(name) {
            Some((params, body)) if params.is_empty() => through(name, body),
            _ => false,
        },
        Expr::Domain(function) => match written_domain(function, env, defs) {
            Some((Some(name), written)) => through(&format!("DOMAIN {name}").into(), written),
            Some((None, written)) => is_lazy_filter_domain(written, env, defs, entered),
            None => false,
        },
        _ => is_symbolic_through(domain, env, defs, entered),
    }
}

/// A set that is, or is in, the domain `S` of a filter `{x \in S : P}`, with a definition,
/// `DOMAIN f` and the branch an `IF` takes looked through to the set they stand for. The
/// condition of such an `IF` is evaluated when the set is reduced, not for each value.
pub(crate) struct ReducedSet<'a> {
    /// Whether a filter over the set is built from its elements, because TLC lists it.
    is_listed: bool,
    written: &'a Expr,
    parts: SetParts<'a>,
}

enum SetParts<'a> {
    Whole,
    Intersection(Box<ReducedSet<'a>>, Box<ReducedSet<'a>>),
    Difference(Box<ReducedSet<'a>>, Box<ReducedSet<'a>>),
    Filter {
        var: &'a Arc<str>,
        domain: Box<ReducedSet<'a>>,
        predicate: &'a Expr,
        is_symbolic: bool,
    },
}

/// The definitions looked through to reach a set, the last one first.
struct Within<'b> {
    definition: &'b Arc<str>,
    outer: Option<&'b Within<'b>>,
}

impl<'b> Within<'b> {
    /// `within` with the definition `name`, which has no value when it is reached from
    /// itself: nothing it is evaluated in changes on the way.
    fn entered(within: Option<&'b Within<'b>>, name: &'b Arc<str>) -> Result<Within<'b>> {
        if Within::holds(within, name) {
            return Err(EvalError::domain_error(format!(
                "the set `{name}` depends on itself"
            )));
        }
        Ok(Within {
            definition: name,
            outer: within,
        })
    }

    fn holds(within: Option<&Self>, name: &Arc<str>) -> bool {
        within.is_some_and(|within| within.definition == name || Within::holds(within.outer, name))
    }
}

impl<'a> ReducedSet<'a> {
    fn reduce(set: &'a Expr, env: &mut Env, defs: &'a Definitions) -> Result<Self> {
        Self::reduce_within(set, None, env, defs)
    }

    /// [`Self::reduce`] of a set that the definitions of `within` lead to.
    fn reduce_within(
        set: &'a Expr,
        within: Option<&Within>,
        env: &mut Env,
        defs: &'a Definitions,
    ) -> Result<Self> {
        let whole = |is_listed| Self {
            is_listed,
            written: set,
            parts: SetParts::Whole,
        };
        match set {
            Expr::If(cond, then, otherwise) => {
                let taken = branch_taken(cond, then, otherwise, env, defs)?;
                Self::reduce_within(taken, within, env, defs)
            }
            Expr::Intersect(left, right) => {
                let left = Self::reduce_within(left, within, env, defs)?;
                let right = Self::reduce_within(right, within, env, defs)?;
                Ok(Self {
                    is_listed: left.is_listed || right.is_listed,
                    written: set,
                    parts: SetParts::Intersection(Box::new(left), Box::new(right)),
                })
            }
            Expr::SetMinus(left, right) => {
                let left = Self::reduce_within(left, within, env, defs)?;
                let right = Self::reduce_within(right, within, env, defs)?;
                Ok(Self {
                    is_listed: left.is_listed,
                    written: set,
                    parts: SetParts::Difference(Box::new(left), Box::new(right)),
                })
            }
            Expr::SetFilter(var, domain, predicate) => {
                let is_symbolic = is_symbolic_set_expr(domain, env, defs);
                let domain = Self::reduce_within(domain, within, env, defs)?;
                Ok(Self {
                    is_listed: domain.is_listed,
                    written: set,
                    parts: SetParts::Filter {
                        var,
                        domain: Box::new(domain),
                        predicate,
                        is_symbolic,
                    },
                })
            }
            Expr::Domain(function) => with_written_domain(function, env, defs, |written, env| {
                Self::reduce_within(written, within, env, defs)
            })
            .unwrap_or_else(|| Ok(whole(true))),
            Expr::Var(name) => match defs.get(name) {
                Some((params, written)) if params.is_empty() && !env.contains_key(name) => {
                    let within = Within::entered(within, name)?;
                    Self::reduce_within(written, Some(&within), env, defs)
                }
                _ => Ok(whole(!is_symbolic_set_expr(set, env, defs))),
            },
            Expr::Cartesian(_) => Ok(whole(false)),
            _ => Ok(whole(!is_symbolic_set_expr(set, env, defs))),
        }
    }

    /// The value of the set, kept when it is constant.
    fn value(&self, env: &mut Env, defs: &Definitions) -> Result<Value> {
        match self.parts {
            SetParts::Whole => eval(self.written, env, defs),
            _ => constant_value(self.written, env, defs, |env| self.built(env, defs)),
        }
    }

    /// The set built as TLC builds it: of `A \cap B` only a side it enumerates is built,
    /// each element tested for membership in the other side, and of `A \ B` the elements
    /// of `A` are tested against `B`, so a symbolic side such as `Nat` or `Seq(S)` is
    /// never built.
    fn built(&self, env: &mut Env, defs: &Definitions) -> Result<Value> {
        match &self.parts {
            SetParts::Whole => eval(self.written, env, defs),
            SetParts::Intersection(left, right) if left.is_listed && right.is_listed => {
                let left = left.value(env, defs)?;
                super::infinite_sets::intersection(left, right.value(env, defs)?)
            }
            SetParts::Intersection(left, right) => {
                let (source, other) = if right.is_listed {
                    (right, left)
                } else {
                    (left, right)
                };
                match source.value(env, defs)? {
                    Value::Set(elements) => other.members_that_are(elements, true, env, defs),
                    source => super::infinite_sets::intersection(source, other.value(env, defs)?),
                }
            }
            SetParts::Difference(left, right) => match left.value(env, defs)? {
                Value::Set(elements) if !right.is_listed => {
                    right.members_that_are(elements, false, env, defs)
                }
                left => super::infinite_sets::difference(left, right.value(env, defs)?),
            },
            SetParts::Filter {
                var,
                domain,
                predicate,
                ..
            } => domain.filtered(var, predicate, env, defs),
        }
    }

    /// The value of `{var \in S : predicate}` for this set `S`.
    fn filtered(
        &self,
        var: &Arc<str>,
        predicate: &Expr,
        env: &mut Env,
        defs: &Definitions,
    ) -> Result<Value> {
        match self.value(env, defs)? {
            Value::Set(elements) => listed_filter(var, elements, predicate, env, defs),
            infinite => Ok(super::infinite_sets::filter(
                var, infinite, predicate, env, defs,
            )),
        }
    }

    /// The `elements` whose membership in the set is `kept`.
    fn members_that_are(
        &self,
        elements: Arc<BTreeSet<Value>>,
        kept: bool,
        env: &mut Env,
        defs: &Definitions,
    ) -> Result<Value> {
        let mut result = BTreeSet::new();
        for element in Arc::unwrap_or_clone(elements) {
            if self.contains(&element, env, defs)? == kept {
                result.insert(element);
            }
        }
        Ok(Value::set(result))
    }

    /// Whether `val` is in the set. TLC builds a filter over a set it lists, evaluating the
    /// predicate on every element; over a set it keeps symbolic (`Nat`, `SUBSET T`,
    /// `[D -> R]`, `Seq(T)`, a record set, a product) it tests `val` in that set, then the
    /// predicate on `val`, so the set is not built.
    fn contains(&self, val: &Value, env: &mut Env, defs: &Definitions) -> Result<bool> {
        match &self.parts {
            SetParts::Whole => in_set_symbolic(val, self.written, env, defs),
            SetParts::Intersection(left, right) => {
                let left = operand_membership(|| left.contains(val, env, defs))?;
                let right = operand_membership(|| right.contains(val, env, defs))?;
                combine(MembershipOf::Intersect, left, right)
            }
            SetParts::Difference(left, right) => {
                let left = operand_membership(|| left.contains(val, env, defs))?;
                let right = operand_membership(|| right.contains(val, env, defs))?;
                combine(MembershipOf::SetMinus, left, right)
            }
            SetParts::Filter { .. } if self.is_listed => {
                value_contains(&operand(self.value(env, defs))?, val)
            }
            SetParts::Filter {
                var,
                domain,
                predicate,
                is_symbolic,
            } => {
                let holds = |env: &mut Env| {
                    Ok(domain.contains(val, env, defs)?
                        && operand(holds_at(val, var, predicate, env, defs))?)
                };
                if *is_symbolic {
                    holds(env)
                } else {
                    in_constant_filter(self.written, val, env, defs, holds)
                }
            }
        }
    }
}

/// A set tested for membership of several values: a filter in it is reduced once, and
/// built once when TLC builds it.
pub(crate) enum TestedSet<'a> {
    Built(Value),
    Reduced(ReducedSet<'a>),
    Written(&'a Expr),
}

impl<'a> TestedSet<'a> {
    pub(crate) fn new(set: &'a Expr, env: &mut Env, defs: &'a Definitions) -> Result<Self> {
        Self::new_within(set, None, env, defs)
    }

    fn new_within(
        set: &'a Expr,
        within: Option<&Within>,
        env: &mut Env,
        defs: &'a Definitions,
    ) -> Result<Self> {
        match set {
            Expr::If(cond, then, otherwise) => {
                let taken = branch_taken(cond, then, otherwise, env, defs)?;
                Self::new_within(taken, within, env, defs)
            }
            Expr::Var(name) if !env.contains_key(name) => match defs.get(name) {
                Some((params, body))
                    if params.is_empty() && is_symbolic_set_expr(body, env, defs) =>
                {
                    let within = Within::entered(within, name)?;
                    Self::new_within(body, Some(&within), env, defs)
                }
                _ => Ok(Self::Written(set)),
            },
            Expr::SetFilter(..) => {
                let reduced = ReducedSet::reduce(set, env, defs)?;
                if reduced.is_listed {
                    Ok(Self::Built(reduced.value(env, defs)?))
                } else {
                    Ok(Self::Reduced(reduced))
                }
            }
            _ => Ok(Self::Written(set)),
        }
    }

    pub(crate) fn contains(&self, val: &Value, env: &mut Env, defs: &Definitions) -> Result<bool> {
        match self {
            Self::Built(set) => value_contains(set, val),
            Self::Reduced(set) => set.contains(val, env, defs),
            Self::Written(set) => in_set_symbolic(val, set, env, defs),
        }
    }
}

fn branch_taken<'a>(
    cond: &Expr,
    then: &'a Expr,
    otherwise: &'a Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<&'a Expr> {
    Ok(if operand(eval_bool(cond, env, defs))? {
        then
    } else {
        otherwise
    })
}

/// `predicate` with `var` bound to `val`.
fn holds_at(
    val: &Value,
    var: &Arc<str>,
    predicate: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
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

/// The set `{var \in elements : predicate}`, built whole, so an error of the
/// predicate on any element is raised.
fn listed_filter(
    var: &Arc<str>,
    elements: Arc<BTreeSet<Value>>,
    predicate: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let prev = env.remove(var);
    let kept = Arc::unwrap_or_clone(elements).into_iter().try_fold(
        BTreeSet::new(),
        |mut kept, element| {
            env.insert(var.clone(), element.clone());
            if eval_bool(predicate, env, defs)? {
                kept.insert(element);
            }
            Ok(kept)
        },
    );
    match prev {
        Some(old) => {
            env.insert(var.clone(), old);
        }
        None => {
            env.remove(var);
        }
    }
    Ok(Value::set(kept?))
}

/// What a membership test does with an intersection or a difference with a listed operand
/// whose operands do not decide it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum UndecidedSet {
    /// It keeps the error: what the set is a part of may still decide.
    Kept,
    /// It kept the error of at least one.
    Met,
    /// It builds the set, as TLC does.
    Built,
}

thread_local! {
    static UNDECIDED_SET: std::cell::Cell<UndecidedSet> =
        const { std::cell::Cell::new(UndecidedSet::Kept) };
}

/// Whether the undecided set just met is to be built; when not, that it was met is noted.
fn may_build_undecided() -> bool {
    UNDECIDED_SET.with(|cell| match cell.get() {
        UndecidedSet::Built => true,
        UndecidedSet::Kept | UndecidedSet::Met => {
            cell.set(UndecidedSet::Met);
            false
        }
    })
}

/// How many elements TLC lists of a set before it stops with an error.
const MOST_LISTED: i64 = 1_000_000;

/// Whether `set` is listed without a large set being built for it, as far as its
/// expression tells: no interval in it is longer than [`MOST_LISTED`], and it has no part
/// that combines its elements, such as `SUBSET S`.
fn is_soon_listed(set: &Expr, env: &mut Env, defs: &Definitions) -> bool {
    if is_symbolic_set_expr(set, env, defs) {
        return false;
    }
    match set {
        Expr::SetRange(lo, hi) => match (eval_int(lo, env, defs), eval_int(hi, env, defs)) {
            (Ok(lo), Ok(hi)) => hi.saturating_sub(lo) < MOST_LISTED,
            _ => false,
        },
        Expr::Powerset(_)
        | Expr::FunctionSet(..)
        | Expr::RecordSet(_)
        | Expr::Cartesian(_)
        | Expr::BigUnion(_)
        | Expr::FnCall(..) => false,
        Expr::Let(_, binding, body) => {
            is_soon_listed(binding, env, defs) && is_soon_listed(body, env, defs)
        }
        Expr::SetFilter(_, domain, _) | Expr::SetMap(_, domain, _) => {
            is_soon_listed(domain, env, defs)
        }
        Expr::Union(l, r) => is_soon_listed(l, env, defs) && is_soon_listed(r, env, defs),
        Expr::SetMinus(l, _) => is_soon_listed(l, env, defs),
        Expr::Intersect(l, r) => is_soon_listed(l, env, defs) || is_soon_listed(r, env, defs),
        Expr::If(_, then, otherwise) => {
            is_soon_listed(then, env, defs) && is_soon_listed(otherwise, env, defs)
        }
        Expr::Var(name) if !env.contains_key(name) => match defs.get(name) {
            Some((params, body)) => params.is_empty() && is_soon_listed(body, env, defs),
            None => true,
        },
        _ => true,
    }
}

/// The membership `test`, of a value or of all members of a set. When the parts of the sets
/// it asks about leave it undecided, it is made again with those sets built that the first
/// one kept as they are written. Where a comparison TLC cannot make is FALSE, so is the
/// first test.
pub(crate) fn decided_membership(mut test: impl FnMut() -> Result<bool>) -> Result<bool> {
    let around = UNDECIDED_SET.replace(UndecidedSet::Kept);
    let before = super::compare::operand_errors();
    let kept = test();
    let is_undecided = matches!(kept, Err(EvalError::Incomparable { .. }))
        && UNDECIDED_SET.get() == UndecidedSet::Met
        && !super::compare::mismatch_is_false()
        && super::compare::operand_errors() == before;
    let membership = match is_undecided {
        true => {
            UNDECIDED_SET.set(UndecidedSet::Built);
            test()
        }
        false => kept,
    };
    UNDECIDED_SET.set(around);
    membership
}

/// `val \in set_expr`, by [`decided_membership`].
pub(crate) fn is_member(
    val: &Value,
    set_expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
    decided_membership(|| in_set_symbolic(val, set_expr, env, defs))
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
                is_subset(val, &operand(eval(inner, env, defs))?)
            } else if let Value::Set(s) = val {
                let inner = operand(resolved(inner, env, defs))?;
                every_part_contained(s.iter().map(|member| inner.contains(member, env, defs)))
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
                let domain = operand(resolved(domain_expr, env, defs))?;
                every_part_contained(seq.iter().map(|e| domain.contains(e, env, defs)))
            } else if let Value::Model(_) = val {
                Ok(false)
            } else {
                Err(not_a_member_or_undecided(val, MembersKind::Sequences))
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
                Err(not_a_member_or_undecided(val, MembersKind::Records))
            }
        }
        Expr::SetRange(lo, hi) => {
            let lo = operand(eval_int(lo, env, defs))?;
            let hi = operand(eval_int(hi, env, defs))?;
            match val {
                Value::Int(number) => Ok((lo..=hi).contains(number)),
                Value::Model(_) => Ok(false),
                _ if lo > hi => Ok(false),
                _ => Err(not_in_interval(val, lo, hi)),
            }
        }
        Expr::Union(l, r) if set_op_is_symbolic(l, r, env, defs) => {
            let (left, right) = membership_in_both(val, l, r, env, defs)?;
            combine(MembershipOf::Union, left, right)
        }
        Expr::Intersect(l, r) if set_op_is_symbolic(l, r, env, defs) => {
            let (left, right) = membership_in_both(val, l, r, env, defs)?;
            match combine(MembershipOf::Intersect, left, right) {
                Err(EvalError::Incomparable { .. })
                    if [l, r].into_iter().any(|set| is_soon_listed(set, env, defs))
                        && may_build_undecided() =>
                {
                    in_evaluated_set(val, set_expr, env, defs)
                }
                membership => membership,
            }
        }
        Expr::SetMinus(l, r) if set_op_is_symbolic(l, r, env, defs) => {
            let (left, right) = membership_in_both(val, l, r, env, defs)?;
            match combine(MembershipOf::SetMinus, left, right) {
                Err(EvalError::Incomparable { .. })
                    if is_soon_listed(l, env, defs) && may_build_undecided() =>
                {
                    in_evaluated_set(val, set_expr, env, defs)
                }
                membership => membership,
            }
        }
        Expr::Cartesian(sets) if is_symbolic_set_expr(set_expr, env, defs) => {
            in_product(val, sets.len(), |(position, item)| {
                in_set_symbolic(item, &sets[position], env, defs)
            })
        }
        Expr::BigUnion(sets) => match in_single_member_union(val, sets, env, defs) {
            Some(membership) => membership,
            None => in_evaluated_set(val, set_expr, env, defs),
        },
        Expr::If(cond, then, otherwise) => {
            let taken = branch_taken(cond, then, otherwise, env, defs)?;
            in_set_symbolic(val, taken, env, defs)
        }
        Expr::Domain(function) => with_written_domain(function, env, defs, |domain, env| {
            in_set_symbolic(val, domain, env, defs)
        })
        .unwrap_or_else(|| in_evaluated_set(val, set_expr, env, defs)),
        Expr::Var(name) if !env.contains_key(name) => match defs.get(name) {
            Some((params, body)) if params.is_empty() && is_symbolic_set_expr(body, env, defs) => {
                in_set_symbolic(val, body, env, defs)
            }
            _ => in_evaluated_set(val, set_expr, env, defs),
        },
        Expr::SetFilter(var, domain, predicate) => {
            if let Some(known) = known_in_filter(set_expr, val, env, defs) {
                return known;
            }
            let reduced = operand(ReducedSet::reduce(domain, env, defs))?;
            if reduced.is_listed {
                let built = operand(constant_value(set_expr, env, defs, |env| {
                    reduced.filtered(var, predicate, env, defs)
                }))?;
                return value_contains(&built, val);
            }
            let holds = |env: &mut Env| {
                Ok(reduced.contains(val, env, defs)?
                    && operand(holds_at(val, var, predicate, env, defs))?)
            };
            if is_symbolic_set_expr(domain, env, defs) {
                holds(env)
            } else {
                in_constant_filter(set_expr, val, env, defs, holds)
            }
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
    let value = eval(binding, env, defs).ok()?;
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

fn in_evaluated_set(
    val: &Value,
    set_expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<bool> {
    value_contains(&operand(eval(set_expr, env, defs))?, val)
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

/// The elements of the set `expr`; an error for a set that is not a list of them.
pub(crate) fn eval_set(expr: &Expr, env: &mut Env, defs: &Definitions) -> Result<BTreeSet<Value>> {
    listed(eval(expr, env, defs)?)
}

/// The elements a quantifier, `CHOOSE` or assignment over the set `expr` takes: of
/// one built from `Nat` or `Int`, those within the bound of
/// [`super::bounded_integers`].
pub(crate) fn eval_set_within_bound(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<BTreeSet<Value>> {
    match eval(expr, env, defs)? {
        Value::Set(set) => Ok(Arc::unwrap_or_clone(set)),
        set => elements_within_bound(&set),
    }
}

pub(crate) fn elements_within_bound(set: &Value) -> Result<BTreeSet<Value>> {
    elements(set, Listing::WithinBound)
}

/// The function `value` as a map, an error when it is over a set that is not
/// enumerated.
pub(crate) fn function_map(value: &Value) -> Result<Option<BTreeMap<Value, Value>>> {
    match value.as_function() {
        AsFunction::Listed(map) => Ok(Some(map)),
        AsFunction::Unlisted(function) => Err(function_not_enumerable(function)),
        AsFunction::NotAFunction => Ok(None),
    }
}

pub(crate) fn eval_fn(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<BTreeMap<Value, Value>> {
    let v = eval(expr, env, defs)?;
    match function_map(&v)? {
        Some(m) => Ok(m),
        None => Err(EvalError::TypeMismatch {
            expected: "Fn",
            got: v,
            context: None,
            span: None,
        }),
    }
}

pub(crate) fn as_record(value: Value) -> Result<Arc<BTreeMap<Arc<str>, Value>>> {
    match value {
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
        Value::LazyFn(function) => Err(function_not_enumerable(&function)),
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
            Value::LazyFn(function) => Err(function_not_enumerable(&function)),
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
        (Value::LazyFn(function), key) => get_nested(&apply(function, key.clone())?, &keys[1..]),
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
        Value::LazyFn(function) => {
            let value = match keys.len() {
                1 => val,
                _ => update_nested_value(&apply(function, keys[0].clone())?, &keys[1..], val)?,
            };
            Ok(updated(function, keys[0].clone(), value))
        }
        _ => Err(EvalError::TypeMismatch {
            expected: "Fn, Record or Tuple",
            got: base.clone(),
            context: Some("nested EXCEPT update"),
            span: None,
        }),
    }
}
