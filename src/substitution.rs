use std::collections::BTreeMap;
use std::sync::Arc;

use crate::ast::Expr;
use crate::eval::{Definitions, STACK_GROWTH, STACK_RED_ZONE, expr_references};

/// A `$`-suffixed name derived from `base` that no `clashes` predicate rejects.
/// The `$` cannot appear in a source identifier, so a name that also avoids every
/// caller-supplied clash source is guaranteed fresh in scope.
pub(crate) fn fresh_name(base: &Arc<str>, clashes: impl Fn(&Arc<str>) -> bool) -> Arc<str> {
    let mut i = 0u64;
    loop {
        let cand: Arc<str> = Arc::from(format!("{base}${i}"));
        if !clashes(&cand) {
            return cand;
        }
        i += 1;
    }
}

/// Substitute into the body of a binder that binds `var`, avoiding capture.
/// `subs` must already exclude any substitution of `var` itself. If `var` occurs
/// free in a replacement, binding it here would capture that occurrence (`{c \in S
/// : c # author}` with `author <- c` would become `c # c`), so `var` is first
/// renamed to a fresh name that clashes with nothing in scope. Returns the
/// (possibly renamed) bound variable and the substituted body.
fn substitute_bound(var: &Arc<str>, body: &Expr, subs: &[(Arc<str>, Expr)]) -> (Arc<str>, Expr) {
    if !subs.iter().any(|(_, repl)| expr_references(repl, var)) {
        return (var.clone(), substitute_expr(body, subs));
    }
    let fresh = fresh_name(var, |cand| {
        expr_references(body, cand)
            || subs
                .iter()
                .any(|(p, r)| p == cand || expr_references(r, cand))
    });
    let renamed = substitute_expr(body, &[(var.clone(), Expr::Var(fresh.clone()))]);
    (fresh, substitute_expr(&renamed, subs))
}

pub fn apply_substitutions(module_defs: &Definitions, subs: &[(Arc<str>, Expr)]) -> Definitions {
    let mut result = BTreeMap::new();
    for (name, (params, body)) in module_defs {
        let (params, body) = substitute_operator(params, body, subs);
        result.insert(name.clone(), (params, Arc::new(body)));
    }
    result
}

/// The operator `params` `body` with `subs` applied, avoiding capture as for a
/// binder: a substitution of a parameter's name does not reach the body, and a
/// parameter whose name a replacement uses is renamed to a fresh name first
/// (`Op(y) == c + y` with `c <- y` becomes `Op(y$0) == y + y$0`).
fn substitute_operator(
    params: &[Arc<str>],
    body: &Expr,
    subs: &[(Arc<str>, Expr)],
) -> (Vec<Arc<str>>, Expr) {
    let free: Vec<(Arc<str>, Expr)> = subs
        .iter()
        .filter(|(target, _)| !params.contains(target))
        .cloned()
        .collect();
    let mut body = body.clone();
    let mut renamed = Vec::with_capacity(params.len());
    for param in params {
        if !free.iter().any(|(_, repl)| expr_references(repl, param)) {
            renamed.push(param.clone());
            continue;
        }
        let fresh = fresh_name(param, |cand| {
            expr_references(&body, cand)
                || params.contains(cand)
                || free
                    .iter()
                    .any(|(p, r)| p == cand || expr_references(r, cand))
        });
        body = substitute_expr(&body, &[(param.clone(), Expr::Var(fresh.clone()))]);
        renamed.push(fresh);
    }
    (renamed, substitute_expr(&body, &free))
}

/// `Op(args)'` (or `I!Op(args)'`) as `LET $primed == Op(args) IN $primed'`: priming an operator with
/// no parameters evaluates its body in the next state, the arguments and every
/// state variable the operator reads included. `$` cannot appear in an identifier,
/// so the name shadows nothing a spec defines.
pub(crate) fn primed_application(call: &Expr) -> Expr {
    let name: Arc<str> = Arc::from("$primed");
    let operator = Expr::Let(
        Arc::from("_params"),
        Box::new(Expr::TupleLit(Vec::new())),
        Box::new(call.clone()),
    );
    Expr::Let(
        name.clone(),
        Box::new(operator),
        Box::new(Expr::Prime(name)),
    )
}

/// `<<A>>_v` as an action: an `A` step that changes `v`.
pub(crate) fn angle_action_step(action: &Expr, subscript: &Expr) -> Expr {
    Expr::And(
        Box::new(action.clone()),
        Box::new(Expr::Neq(
            Box::new(primed_application(subscript)),
            Box::new(subscript.clone()),
        )),
    )
}

fn prime_expr(expr: &Expr) -> Expr {
    let p = |e: &Expr| Box::new(prime_expr(e));
    match expr {
        Expr::Var(name) => Expr::Prime(name.clone()),

        Expr::Lit(_)
        | Expr::Prime(_)
        | Expr::OldValue
        | Expr::Unbounded(..)
        | Expr::Unparsed(_)
        | Expr::JavaTime
        | Expr::SystemTime
        | Expr::Any
        | Expr::EmptyBag => expr.clone(),

        Expr::FnApp(f, a) => Expr::FnApp(p(f), p(a)),
        Expr::RecordAccess(r, field) => Expr::RecordAccess(p(r), field.clone()),
        Expr::TupleAccess(t, idx) => Expr::TupleAccess(p(t), *idx),

        Expr::And(l, r) => Expr::And(p(l), p(r)),
        Expr::Or(l, r) => Expr::Or(p(l), p(r)),
        Expr::Not(e) => Expr::Not(p(e)),
        Expr::Implies(l, r) => Expr::Implies(p(l), p(r)),
        Expr::Equiv(l, r) => Expr::Equiv(p(l), p(r)),
        Expr::Eq(l, r) => Expr::Eq(p(l), p(r)),
        Expr::Neq(l, r) => Expr::Neq(p(l), p(r)),
        Expr::In(l, r) => Expr::In(p(l), p(r)),
        Expr::NotIn(l, r) => Expr::NotIn(p(l), p(r)),

        Expr::Add(l, r) => Expr::Add(p(l), p(r)),
        Expr::Sub(l, r) => Expr::Sub(p(l), p(r)),
        Expr::Mul(l, r) => Expr::Mul(p(l), p(r)),
        Expr::Div(l, r) => Expr::Div(p(l), p(r)),
        Expr::Mod(l, r) => Expr::Mod(p(l), p(r)),
        Expr::Exp(l, r) => Expr::Exp(p(l), p(r)),
        Expr::Neg(e) => Expr::Neg(p(e)),
        Expr::BitwiseAnd(l, r) => Expr::BitwiseAnd(p(l), p(r)),
        Expr::TransitiveClosure(e) => Expr::TransitiveClosure(p(e)),
        Expr::ReflexiveTransitiveClosure(e) => Expr::ReflexiveTransitiveClosure(p(e)),
        Expr::ActionCompose(l, r) => Expr::ActionCompose(p(l), p(r)),
        Expr::Lt(l, r) => Expr::Lt(p(l), p(r)),
        Expr::Le(l, r) => Expr::Le(p(l), p(r)),
        Expr::Gt(l, r) => Expr::Gt(p(l), p(r)),
        Expr::Ge(l, r) => Expr::Ge(p(l), p(r)),

        Expr::SetEnum(elems) => Expr::SetEnum(elems.iter().map(prime_expr).collect()),
        Expr::SetRange(l, r) => Expr::SetRange(p(l), p(r)),
        Expr::SetFilter(var, domain, pred) => Expr::SetFilter(var.clone(), p(domain), p(pred)),
        Expr::SetMap(var, domain, body) => Expr::SetMap(var.clone(), p(domain), p(body)),
        Expr::Union(l, r) => Expr::Union(p(l), p(r)),
        Expr::Intersect(l, r) => Expr::Intersect(p(l), p(r)),
        Expr::SetMinus(l, r) => Expr::SetMinus(p(l), p(r)),
        Expr::Cartesian(sets) => Expr::Cartesian(sets.iter().map(prime_expr).collect()),
        Expr::Subset(l, r) => Expr::Subset(p(l), p(r)),
        Expr::ProperSubset(l, r) => Expr::ProperSubset(p(l), p(r)),
        Expr::Powerset(e) => Expr::Powerset(p(e)),
        Expr::Cardinality(e) => Expr::Cardinality(p(e)),
        Expr::IsFiniteSet(e) => Expr::IsFiniteSet(p(e)),
        Expr::BigUnion(e) => Expr::BigUnion(p(e)),

        Expr::Exists(var, domain, body) => Expr::Exists(var.clone(), p(domain), p(body)),
        Expr::Forall(var, domain, body) => Expr::Forall(var.clone(), p(domain), p(body)),
        Expr::Choose(var, domain, body) => Expr::Choose(var.clone(), p(domain), p(body)),
        Expr::ChooseUnbounded(var, body) => Expr::ChooseUnbounded(var.clone(), p(body)),

        Expr::FnDef(var, domain, body) => Expr::FnDef(var.clone(), p(domain), p(body)),
        Expr::FnCall(_, _) | Expr::QualifiedCall(_, _, _) => primed_application(expr),
        Expr::Lambda(params, body) => Expr::Lambda(params.clone(), p(body)),
        Expr::FnMerge(l, r) => Expr::FnMerge(p(l), p(r)),
        Expr::SingleFn(l, r) => Expr::SingleFn(p(l), p(r)),
        Expr::CustomOp(name, l, r) => Expr::CustomOp(name.clone(), p(l), p(r)),
        Expr::Except(base, updates) => {
            let new_updates: Vec<_> = updates
                .iter()
                .map(|(keys, val)| {
                    let new_keys: Vec<_> = keys.iter().map(prime_expr).collect();
                    (new_keys, prime_expr(val))
                })
                .collect();
            Expr::Except(p(base), new_updates)
        }
        Expr::Domain(e) => Expr::Domain(p(e)),
        Expr::FunctionSet(l, r) => Expr::FunctionSet(p(l), p(r)),

        Expr::RecordLit(fields) => Expr::RecordLit(
            fields
                .iter()
                .map(|(name, val)| (name.clone(), prime_expr(val)))
                .collect(),
        ),
        Expr::RecordSet(fields) => Expr::RecordSet(
            fields
                .iter()
                .map(|(name, val)| (name.clone(), prime_expr(val)))
                .collect(),
        ),

        Expr::TupleLit(elems) => Expr::TupleLit(elems.iter().map(prime_expr).collect()),

        Expr::Len(e) => Expr::Len(p(e)),
        Expr::Head(e) => Expr::Head(p(e)),
        Expr::Tail(e) => Expr::Tail(p(e)),
        Expr::Append(l, r) => Expr::Append(p(l), p(r)),
        Expr::Concat(l, r) => Expr::Concat(p(l), p(r)),
        Expr::SubSeq(seq, lo, hi) => Expr::SubSeq(p(seq), p(lo), p(hi)),
        Expr::SelectSeq(seq, test) => Expr::SelectSeq(p(seq), p(test)),
        Expr::SeqSet(e) => Expr::SeqSet(p(e)),
        Expr::Print(a, b) => Expr::Print(p(a), p(b)),
        Expr::PrintT(e) => Expr::PrintT(p(e)),
        Expr::Assert(a, b) => Expr::Assert(p(a), p(b)),
        Expr::Permutations(e) => Expr::Permutations(p(e)),
        Expr::SortSeq(a, b) => Expr::SortSeq(p(a), p(b)),
        Expr::TLCToString(e) => Expr::TLCToString(p(e)),
        Expr::RandomElement(e) => Expr::RandomElement(p(e)),
        Expr::TLCGet(e) => Expr::TLCGet(p(e)),
        Expr::TLCSet(a, b) => Expr::TLCSet(p(a), p(b)),
        Expr::TLCEval(e) => Expr::TLCEval(p(e)),

        Expr::IsABag(e) => Expr::IsABag(p(e)),
        Expr::BagToSet(e) => Expr::BagToSet(p(e)),
        Expr::SetToBag(e) => Expr::SetToBag(p(e)),
        Expr::BagIn(l, r) => Expr::BagIn(p(l), p(r)),
        Expr::BagAdd(l, r) => Expr::BagAdd(p(l), p(r)),
        Expr::BagSub(l, r) => Expr::BagSub(p(l), p(r)),
        Expr::BagUnion(e) => Expr::BagUnion(p(e)),
        Expr::SqSubseteq(l, r) => Expr::SqSubseteq(p(l), p(r)),
        Expr::SubBag(e) => Expr::SubBag(p(e)),
        Expr::BagOfAll(l, r) => Expr::BagOfAll(p(l), p(r)),
        Expr::BagCardinality(e) => Expr::BagCardinality(p(e)),
        Expr::CopiesIn(l, r) => Expr::CopiesIn(p(l), p(r)),

        Expr::If(cond, then_br, else_br) => Expr::If(p(cond), p(then_br), p(else_br)),
        Expr::Let(_, _, body) if crate::eval::contains_enabled(body) => primed_application(expr),
        Expr::Let(var, binding, body) => Expr::Let(var.clone(), p(binding), p(body)),
        Expr::Case(branches) => Expr::Case(
            branches
                .iter()
                .map(|(cond, result)| (prime_expr(cond), prime_expr(result)))
                .collect(),
        ),

        Expr::Unchanged(_) => expr.clone(),

        Expr::Always(e) => Expr::Always(p(e)),
        Expr::Eventually(e) => Expr::Eventually(p(e)),
        Expr::LeadsTo(l, r) => Expr::LeadsTo(p(l), p(r)),
        Expr::WeakFairness(subscript, action) => Expr::WeakFairness(p(subscript), p(action)),
        Expr::StrongFairness(subscript, action) => Expr::StrongFairness(p(subscript), p(action)),
        Expr::BoxAction(action, subscript) => Expr::BoxAction(p(action), p(subscript)),
        Expr::DiamondAction(action, subscript) => Expr::DiamondAction(p(action), p(subscript)),
        Expr::EnabledOp(_) => primed_application(expr),

        Expr::LabeledAction(label, action) => Expr::LabeledAction(label.clone(), p(action)),
    }
}

/// `UNCHANGED vars` with `subs` applied: a name replaced by a name or a tuple of
/// names stays in the `UNCHANGED` as those names, and one replaced by any other
/// expression `e` becomes `e' = e`.
fn substitute_unchanged(vars: &[Arc<str>], subs: &[(Arc<str>, Expr)]) -> Expr {
    let mut names = Vec::new();
    let mut equations = Vec::new();
    for name in vars {
        match subs.iter().find(|(param, _)| param == name) {
            Some((_, replacement)) => match unchanged_names(replacement) {
                Some(replaced) => names.extend(replaced),
                None => equations.push(Expr::Eq(
                    Box::new(prime_expr(replacement)),
                    Box::new(replacement.clone()),
                )),
            },
            None => names.push(name.clone()),
        }
    }
    let unchanged = (!names.is_empty()).then_some(Expr::Unchanged(names));
    unchanged
        .into_iter()
        .chain(equations)
        .reduce(|left, right| Expr::And(Box::new(left), Box::new(right)))
        .unwrap_or_else(|| Expr::Unchanged(Vec::new()))
}

/// The names `expr` is made of when it is a name or a tuple of them, nested or
/// not, as `UNCHANGED` lists them.
fn unchanged_names(expr: &Expr) -> Option<Vec<Arc<str>>> {
    match expr {
        Expr::Var(name) => Some(vec![name.clone()]),
        Expr::TupleLit(elements) => elements.iter().try_fold(Vec::new(), |mut names, element| {
            names.extend(unchanged_names(element)?);
            Some(names)
        }),
        _ => None,
    }
}

pub fn substitute_expr(expr: &Expr, subs: &[(Arc<str>, Expr)]) -> Expr {
    stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || substitute_node(expr, subs))
}

fn substitute_node(expr: &Expr, subs: &[(Arc<str>, Expr)]) -> Expr {
    match expr {
        Expr::Var(name) => {
            for (param, replacement) in subs {
                if param == name {
                    return replacement.clone();
                }
            }
            Expr::Var(name.clone())
        }

        Expr::And(l, r) => Expr::And(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Or(l, r) => Expr::Or(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Not(e) => Expr::Not(Box::new(substitute_expr(e, subs))),
        Expr::Implies(l, r) => Expr::Implies(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Equiv(l, r) => Expr::Equiv(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Eq(l, r) => Expr::Eq(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Neq(l, r) => Expr::Neq(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::In(l, r) => Expr::In(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::NotIn(l, r) => Expr::NotIn(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),

        Expr::Add(l, r) => Expr::Add(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Sub(l, r) => Expr::Sub(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Mul(l, r) => Expr::Mul(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Div(l, r) => Expr::Div(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Mod(l, r) => Expr::Mod(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Exp(l, r) => Expr::Exp(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Neg(e) => Expr::Neg(Box::new(substitute_expr(e, subs))),
        Expr::BitwiseAnd(l, r) => Expr::BitwiseAnd(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::TransitiveClosure(e) => Expr::TransitiveClosure(Box::new(substitute_expr(e, subs))),
        Expr::ReflexiveTransitiveClosure(e) => {
            Expr::ReflexiveTransitiveClosure(Box::new(substitute_expr(e, subs)))
        }
        Expr::ActionCompose(l, r) => Expr::ActionCompose(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Lt(l, r) => Expr::Lt(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Le(l, r) => Expr::Le(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Gt(l, r) => Expr::Gt(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Ge(l, r) => Expr::Ge(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),

        Expr::SetEnum(elems) => {
            Expr::SetEnum(elems.iter().map(|e| substitute_expr(e, subs)).collect())
        }
        Expr::SetRange(l, r) => Expr::SetRange(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::SetFilter(var, domain, pred) => {
            let filtered_subs: Vec<_> = subs.iter().filter(|(p, _)| p != var).cloned().collect();
            let (nvar, npred) = substitute_bound(var, pred, &filtered_subs);
            Expr::SetFilter(
                nvar,
                Box::new(substitute_expr(domain, subs)),
                Box::new(npred),
            )
        }
        Expr::SetMap(var, domain, body) => {
            let filtered_subs: Vec<_> = subs.iter().filter(|(p, _)| p != var).cloned().collect();
            let (nvar, nbody) = substitute_bound(var, body, &filtered_subs);
            Expr::SetMap(
                nvar,
                Box::new(substitute_expr(domain, subs)),
                Box::new(nbody),
            )
        }
        Expr::Union(l, r) => Expr::Union(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Intersect(l, r) => Expr::Intersect(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::SetMinus(l, r) => Expr::SetMinus(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Cartesian(sets) => {
            Expr::Cartesian(sets.iter().map(|e| substitute_expr(e, subs)).collect())
        }
        Expr::Subset(l, r) => Expr::Subset(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::ProperSubset(l, r) => Expr::ProperSubset(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Powerset(e) => Expr::Powerset(Box::new(substitute_expr(e, subs))),
        Expr::Cardinality(e) => Expr::Cardinality(Box::new(substitute_expr(e, subs))),
        Expr::IsFiniteSet(e) => Expr::IsFiniteSet(Box::new(substitute_expr(e, subs))),
        Expr::BigUnion(e) => Expr::BigUnion(Box::new(substitute_expr(e, subs))),

        Expr::Exists(var, domain, body) => {
            let filtered_subs: Vec<_> = subs.iter().filter(|(p, _)| p != var).cloned().collect();
            let (nvar, nbody) = substitute_bound(var, body, &filtered_subs);
            Expr::Exists(
                nvar,
                Box::new(substitute_expr(domain, subs)),
                Box::new(nbody),
            )
        }
        Expr::Forall(var, domain, body) => {
            let filtered_subs: Vec<_> = subs.iter().filter(|(p, _)| p != var).cloned().collect();
            let (nvar, nbody) = substitute_bound(var, body, &filtered_subs);
            Expr::Forall(
                nvar,
                Box::new(substitute_expr(domain, subs)),
                Box::new(nbody),
            )
        }
        Expr::Choose(var, domain, body) => {
            let filtered_subs: Vec<_> = subs.iter().filter(|(p, _)| p != var).cloned().collect();
            let (nvar, nbody) = substitute_bound(var, body, &filtered_subs);
            Expr::Choose(
                nvar,
                Box::new(substitute_expr(domain, subs)),
                Box::new(nbody),
            )
        }
        Expr::ChooseUnbounded(var, body) => {
            let filtered_subs: Vec<_> = subs.iter().filter(|(p, _)| p != var).cloned().collect();
            let (nvar, nbody) = substitute_bound(var, body, &filtered_subs);
            Expr::ChooseUnbounded(nvar, Box::new(nbody))
        }

        Expr::FnApp(f, arg) => Expr::FnApp(
            Box::new(substitute_expr(f, subs)),
            Box::new(substitute_expr(arg, subs)),
        ),
        Expr::FnDef(var, domain, body) => {
            let filtered_subs: Vec<_> = subs.iter().filter(|(p, _)| p != var).cloned().collect();
            let (nvar, nbody) = substitute_bound(var, body, &filtered_subs);
            Expr::FnDef(
                nvar,
                Box::new(substitute_expr(domain, subs)),
                Box::new(nbody),
            )
        }
        Expr::FnCall(name, args) => {
            let args: Vec<Expr> = args.iter().map(|a| substitute_expr(a, subs)).collect();
            match subs.iter().find(|(param, _)| param == name).map(|(_, r)| r) {
                Some(Expr::Var(operator)) => Expr::FnCall(operator.clone(), args),
                Some(Expr::QualifiedCall(instance, operator, instance_args))
                    if instance_args.is_empty() =>
                {
                    Expr::QualifiedCall(instance.clone(), operator.clone(), args)
                }
                Some(Expr::Lambda(params, body)) if params.len() == args.len() => {
                    let bindings: Vec<(Arc<str>, Expr)> =
                        params.iter().cloned().zip(args).collect();
                    substitute_expr(body, &bindings)
                }
                _ => Expr::FnCall(name.clone(), args),
            }
        }
        Expr::Lambda(params, body) => {
            let filtered_subs: Vec<_> = subs
                .iter()
                .filter(|(p, _)| !params.contains(p))
                .cloned()
                .collect();
            let mut renames: Vec<(Arc<str>, Expr)> = Vec::new();
            let mut new_params: Vec<Arc<str>> = Vec::with_capacity(params.len());
            for prm in params {
                if filtered_subs.iter().any(|(_, r)| expr_references(r, prm)) {
                    let fresh = fresh_name(prm, |cand| {
                        expr_references(body, cand)
                            || new_params.contains(cand)
                            || filtered_subs
                                .iter()
                                .any(|(p, r)| p == cand || expr_references(r, cand))
                    });
                    renames.push((prm.clone(), Expr::Var(fresh.clone())));
                    new_params.push(fresh);
                } else {
                    new_params.push(prm.clone());
                }
            }
            let renamed = if renames.is_empty() {
                (**body).clone()
            } else {
                substitute_expr(body, &renames)
            };
            Expr::Lambda(
                new_params,
                Box::new(substitute_expr(&renamed, &filtered_subs)),
            )
        }
        Expr::FnMerge(l, r) => Expr::FnMerge(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::SingleFn(l, r) => Expr::SingleFn(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::CustomOp(name, l, r) => {
            let (l, r) = (substitute_expr(l, subs), substitute_expr(r, subs));
            let key = if name.starts_with('\\') {
                name.clone()
            } else {
                crate::ast::infix_key(name)
            };
            match subs.iter().find(|(param, _)| *param == key).map(|(_, r)| r) {
                Some(Expr::Var(operator)) => {
                    Expr::CustomOp(operator.clone(), Box::new(l), Box::new(r))
                }
                Some(Expr::QualifiedCall(instance, operator, instance_args))
                    if instance_args.is_empty() =>
                {
                    Expr::QualifiedCall(instance.clone(), operator.clone(), vec![l, r])
                }
                Some(Expr::Lambda(params, body)) if params.len() == 2 => {
                    let bindings: Vec<(Arc<str>, Expr)> =
                        params.iter().cloned().zip([l, r]).collect();
                    substitute_expr(body, &bindings)
                }
                _ => Expr::CustomOp(name.clone(), Box::new(l), Box::new(r)),
            }
        }
        Expr::Except(base, updates) => {
            let new_updates: Vec<_> = updates
                .iter()
                .map(|(keys, val)| {
                    let new_keys: Vec<_> = keys.iter().map(|k| substitute_expr(k, subs)).collect();
                    (new_keys, substitute_expr(val, subs))
                })
                .collect();
            Expr::Except(Box::new(substitute_expr(base, subs)), new_updates)
        }
        Expr::Domain(e) => Expr::Domain(Box::new(substitute_expr(e, subs))),
        Expr::FunctionSet(l, r) => Expr::FunctionSet(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),

        Expr::RecordLit(fields) => Expr::RecordLit(
            fields
                .iter()
                .map(|(name, val)| (name.clone(), substitute_expr(val, subs)))
                .collect(),
        ),
        Expr::RecordSet(fields) => Expr::RecordSet(
            fields
                .iter()
                .map(|(name, val)| (name.clone(), substitute_expr(val, subs)))
                .collect(),
        ),
        Expr::RecordAccess(rec, field) => {
            Expr::RecordAccess(Box::new(substitute_expr(rec, subs)), field.clone())
        }

        Expr::TupleLit(elems) => {
            Expr::TupleLit(elems.iter().map(|e| substitute_expr(e, subs)).collect())
        }
        Expr::TupleAccess(tup, idx) => {
            Expr::TupleAccess(Box::new(substitute_expr(tup, subs)), *idx)
        }

        Expr::Len(e) => Expr::Len(Box::new(substitute_expr(e, subs))),
        Expr::Head(e) => Expr::Head(Box::new(substitute_expr(e, subs))),
        Expr::Tail(e) => Expr::Tail(Box::new(substitute_expr(e, subs))),
        Expr::Append(l, r) => Expr::Append(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::Concat(l, r) => Expr::Concat(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::SubSeq(seq, start, end) => Expr::SubSeq(
            Box::new(substitute_expr(seq, subs)),
            Box::new(substitute_expr(start, subs)),
            Box::new(substitute_expr(end, subs)),
        ),
        Expr::SelectSeq(seq, test) => Expr::SelectSeq(
            Box::new(substitute_expr(seq, subs)),
            Box::new(substitute_expr(test, subs)),
        ),
        Expr::SeqSet(e) => Expr::SeqSet(Box::new(substitute_expr(e, subs))),

        Expr::If(cond, then_br, else_br) => Expr::If(
            Box::new(substitute_expr(cond, subs)),
            Box::new(substitute_expr(then_br, subs)),
            Box::new(substitute_expr(else_br, subs)),
        ),
        Expr::Let(..) if let Some((params, body)) = crate::eval::parameterized_let_op(expr) => {
            let (params, body) = substitute_operator(&params, body, subs);
            Expr::Let(
                Arc::from("_params"),
                Box::new(Expr::TupleLit(params.into_iter().map(Expr::Var).collect())),
                Box::new(body),
            )
        }
        Expr::Let(var, binding, body) => {
            let binding = substitute_expr(binding, subs);
            let filtered_subs: Vec<_> = subs.iter().filter(|(p, _)| p != var).cloned().collect();
            if matches!(binding, Expr::Lambda(_, _)) {
                let mut with_operator = filtered_subs;
                with_operator.push((var.clone(), binding));
                return substitute_expr(body, &with_operator);
            }
            let (nvar, nbody) = substitute_bound(var, body, &filtered_subs);
            Expr::Let(nvar, Box::new(binding), Box::new(nbody))
        }
        Expr::Case(branches) => Expr::Case(
            branches
                .iter()
                .map(|(cond, result)| (substitute_expr(cond, subs), substitute_expr(result, subs)))
                .collect(),
        ),

        Expr::Unchanged(vars) => substitute_unchanged(vars, subs),
        Expr::Prime(var) => {
            for (param, replacement) in subs {
                if param == var {
                    return prime_expr(replacement);
                }
            }
            Expr::Prime(var.clone())
        }

        Expr::Always(e) => Expr::Always(Box::new(substitute_expr(e, subs))),
        Expr::Eventually(e) => Expr::Eventually(Box::new(substitute_expr(e, subs))),
        Expr::LeadsTo(l, r) => Expr::LeadsTo(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::WeakFairness(subscript, action) => Expr::WeakFairness(
            Box::new(substitute_expr(subscript, subs)),
            Box::new(substitute_expr(action, subs)),
        ),
        Expr::StrongFairness(subscript, action) => Expr::StrongFairness(
            Box::new(substitute_expr(subscript, subs)),
            Box::new(substitute_expr(action, subs)),
        ),
        Expr::BoxAction(action, subscript) => Expr::BoxAction(
            Box::new(substitute_expr(action, subs)),
            Box::new(substitute_expr(subscript, subs)),
        ),
        Expr::DiamondAction(action, subscript) => Expr::DiamondAction(
            Box::new(substitute_expr(action, subs)),
            Box::new(substitute_expr(subscript, subs)),
        ),
        Expr::EnabledOp(e) => Expr::EnabledOp(Box::new(substitute_expr(e, subs))),

        Expr::QualifiedCall(inst, op, args) => Expr::QualifiedCall(
            Box::new(substitute_expr(inst, subs)),
            op.clone(),
            args.iter().map(|a| substitute_expr(a, subs)).collect(),
        ),

        Expr::LabeledAction(label, action) => {
            Expr::LabeledAction(label.clone(), Box::new(substitute_expr(action, subs)))
        }

        Expr::Print(a, b) => Expr::Print(
            Box::new(substitute_expr(a, subs)),
            Box::new(substitute_expr(b, subs)),
        ),
        Expr::PrintT(e) => Expr::PrintT(Box::new(substitute_expr(e, subs))),
        Expr::Assert(a, b) => Expr::Assert(
            Box::new(substitute_expr(a, subs)),
            Box::new(substitute_expr(b, subs)),
        ),
        Expr::Permutations(e) => Expr::Permutations(Box::new(substitute_expr(e, subs))),
        Expr::SortSeq(a, b) => Expr::SortSeq(
            Box::new(substitute_expr(a, subs)),
            Box::new(substitute_expr(b, subs)),
        ),
        Expr::TLCToString(e) => Expr::TLCToString(Box::new(substitute_expr(e, subs))),
        Expr::RandomElement(e) => Expr::RandomElement(Box::new(substitute_expr(e, subs))),
        Expr::TLCGet(e) => Expr::TLCGet(Box::new(substitute_expr(e, subs))),
        Expr::TLCSet(a, b) => Expr::TLCSet(
            Box::new(substitute_expr(a, subs)),
            Box::new(substitute_expr(b, subs)),
        ),
        Expr::TLCEval(e) => Expr::TLCEval(Box::new(substitute_expr(e, subs))),

        Expr::IsABag(e) => Expr::IsABag(Box::new(substitute_expr(e, subs))),
        Expr::BagToSet(e) => Expr::BagToSet(Box::new(substitute_expr(e, subs))),
        Expr::SetToBag(e) => Expr::SetToBag(Box::new(substitute_expr(e, subs))),
        Expr::BagIn(l, r) => Expr::BagIn(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::BagAdd(l, r) => Expr::BagAdd(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::BagSub(l, r) => Expr::BagSub(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::BagUnion(e) => Expr::BagUnion(Box::new(substitute_expr(e, subs))),
        Expr::SqSubseteq(l, r) => Expr::SqSubseteq(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::SubBag(e) => Expr::SubBag(Box::new(substitute_expr(e, subs))),
        Expr::BagOfAll(l, r) => Expr::BagOfAll(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::BagCardinality(e) => Expr::BagCardinality(Box::new(substitute_expr(e, subs))),
        Expr::CopiesIn(l, r) => Expr::CopiesIn(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),

        Expr::Lit(_)
        | Expr::OldValue
        | Expr::Unbounded(..)
        | Expr::Unparsed(_)
        | Expr::JavaTime
        | Expr::SystemTime
        | Expr::Any
        | Expr::EmptyBag => expr.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Value;

    #[test]
    fn a_call_of_a_parameter_bound_to_an_operator_calls_the_operator() {
        let call = Expr::FnCall(var("F"), vec![Expr::Var(var("x"))]);
        assert_eq!(
            substitute_expr(&call, &[(var("F"), Expr::Var(var("Lt")))]),
            Expr::FnCall(var("Lt"), vec![Expr::Var(var("x"))])
        );
        let lambda = Expr::Lambda(
            vec![var("v")],
            Box::new(Expr::Lt(
                Box::new(Expr::Var(var("v"))),
                Box::new(lit_int(3)),
            )),
        );
        assert_eq!(
            substitute_expr(&call, &[(var("F"), lambda)]),
            Expr::Lt(Box::new(Expr::Var(var("x"))), Box::new(lit_int(3)))
        );
    }

    #[test]
    fn a_let_bound_to_an_operator_is_substituted_into_its_body() {
        let body = Expr::FnCall(var("G"), vec![lit_int(1)]);
        let expr = Expr::Let(var("G"), Box::new(Expr::Var(var("F"))), Box::new(body));
        let lambda = Expr::Lambda(vec![var("v")], Box::new(Expr::Var(var("v"))));
        assert_eq!(substitute_expr(&expr, &[(var("F"), lambda)]), lit_int(1));
    }

    fn var(name: &str) -> Arc<str> {
        Arc::from(name)
    }

    fn var_expr(name: &str) -> Expr {
        Expr::Var(var(name))
    }

    fn lit_int(n: i64) -> Expr {
        Expr::Lit(Value::Int(n))
    }

    #[test]
    fn substitute_var_matches() {
        let subs = vec![(var("x"), lit_int(42))];
        let result = substitute_expr(&var_expr("x"), &subs);
        assert_eq!(result, lit_int(42));
    }

    #[test]
    fn substitute_var_no_match() {
        let subs = vec![(var("x"), lit_int(42))];
        let result = substitute_expr(&var_expr("y"), &subs);
        assert_eq!(result, var_expr("y"));
    }

    #[test]
    fn substitute_nested_and() {
        let subs = vec![(var("a"), lit_int(1))];
        let expr = Expr::And(
            Box::new(Expr::Eq(Box::new(var_expr("a")), Box::new(lit_int(0)))),
            Box::new(var_expr("b")),
        );
        let result = substitute_expr(&expr, &subs);
        let expected = Expr::And(
            Box::new(Expr::Eq(Box::new(lit_int(1)), Box::new(lit_int(0)))),
            Box::new(var_expr("b")),
        );
        assert_eq!(result, expected);
    }

    #[test]
    fn substitute_respects_binding_scope() {
        let subs = vec![(var("x"), lit_int(99))];
        let expr = Expr::Exists(
            var("x"),
            Box::new(Expr::SetEnum(vec![lit_int(1), lit_int(2)])),
            Box::new(Expr::Eq(Box::new(var_expr("x")), Box::new(lit_int(1)))),
        );
        let result = substitute_expr(&expr, &subs);
        if let Expr::Exists(_, _, body) = &result {
            assert_eq!(
                **body,
                Expr::Eq(Box::new(var_expr("x")), Box::new(lit_int(1)))
            );
        } else {
            panic!("expected Exists");
        }
    }

    #[test]
    fn substitute_let_binding_scope() {
        let subs = vec![(var("x"), lit_int(99))];
        let expr = Expr::Let(var("x"), Box::new(lit_int(5)), Box::new(var_expr("x")));
        let result = substitute_expr(&expr, &subs);
        if let Expr::Let(_, binding, body) = &result {
            assert_eq!(**binding, lit_int(5));
            assert_eq!(**body, var_expr("x"));
        } else {
            panic!("expected Let");
        }
    }

    #[test]
    fn apply_substitutions_replaces_in_defs() {
        let mut defs: Definitions = BTreeMap::new();
        defs.insert(
            var("Op"),
            (
                vec![],
                Expr::Add(Box::new(var_expr("N")), Box::new(lit_int(1))).into(),
            ),
        );
        let subs = vec![(var("N"), lit_int(10))];
        let result = apply_substitutions(&defs, &subs);
        let (_, body) = result.get(&var("Op")).expect("Op should exist");
        assert_eq!(
            **body,
            Expr::Add(Box::new(lit_int(10)), Box::new(lit_int(1)))
        );
    }

    #[test]
    fn substitute_literal_unchanged() {
        let subs = vec![(var("x"), var_expr("y"))];
        let result = substitute_expr(&lit_int(42), &subs);
        assert_eq!(result, lit_int(42));
    }

    #[test]
    fn substitute_if_then_else() {
        let subs = vec![(var("c"), Expr::Lit(Value::Bool(true)))];
        let expr = Expr::If(
            Box::new(var_expr("c")),
            Box::new(lit_int(1)),
            Box::new(lit_int(2)),
        );
        let result = substitute_expr(&expr, &subs);
        let expected = Expr::If(
            Box::new(Expr::Lit(Value::Bool(true))),
            Box::new(lit_int(1)),
            Box::new(lit_int(2)),
        );
        assert_eq!(result, expected);
    }

    #[test]
    fn prime_simple_var() {
        let result = prime_expr(&var_expr("x"));
        assert_eq!(result, Expr::Prime(var("x")));
    }

    #[test]
    fn prime_fn_app() {
        let expr = Expr::FnApp(Box::new(var_expr("channels")), Box::new(lit_int(1)));
        let result = prime_expr(&expr);
        let expected = Expr::FnApp(Box::new(Expr::Prime(var("channels"))), Box::new(lit_int(1)));
        assert_eq!(result, expected);
    }

    #[test]
    fn prime_binary_add() {
        let expr = Expr::Add(Box::new(var_expr("a")), Box::new(var_expr("b")));
        let result = prime_expr(&expr);
        let expected = Expr::Add(
            Box::new(Expr::Prime(var("a"))),
            Box::new(Expr::Prime(var("b"))),
        );
        assert_eq!(result, expected);
    }

    #[test]
    fn prime_if_then_else() {
        let expr = Expr::If(
            Box::new(var_expr("cond")),
            Box::new(var_expr("a")),
            Box::new(var_expr("b")),
        );
        let result = prime_expr(&expr);
        let expected = Expr::If(
            Box::new(Expr::Prime(var("cond"))),
            Box::new(Expr::Prime(var("a"))),
            Box::new(Expr::Prime(var("b"))),
        );
        assert_eq!(result, expected);
    }

    #[test]
    fn prime_literal_unchanged() {
        let expr = lit_int(42);
        let result = prime_expr(&expr);
        assert_eq!(result, lit_int(42));
    }

    #[test]
    fn prime_record_access() {
        let expr = Expr::RecordAccess(Box::new(var_expr("state")), var("field"));
        let result = prime_expr(&expr);
        let expected = Expr::RecordAccess(Box::new(Expr::Prime(var("state"))), var("field"));
        assert_eq!(result, expected);
    }

    #[test]
    fn substitute_prime_with_binary_replacement() {
        let subs = vec![(
            var("x"),
            Expr::Add(Box::new(var_expr("a")), Box::new(var_expr("b"))),
        )];
        let expr = Expr::Prime(var("x"));
        let result = substitute_expr(&expr, &subs);
        let expected = Expr::Add(
            Box::new(Expr::Prime(var("a"))),
            Box::new(Expr::Prime(var("b"))),
        );
        assert_eq!(result, expected);
    }
}
