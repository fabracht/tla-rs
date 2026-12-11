use super::Definitions;
use super::contains_prime_ref;
use super::core::eval;
use super::error::{EvalError, Result};
#[cfg(feature = "profiling")]
use super::global_state::PROFILING_STATS;
use super::helpers::eval_set;
use crate::ast::{Env, Expr, Value};
use std::collections::BTreeSet;
use std::sync::Arc;
#[cfg(feature = "profiling")]
use std::time::Instant;

trait CandidateTarget {
    fn match_var(&self, name: &Arc<str>) -> Option<usize>;
    fn insert(&mut self, idx: usize, val: Value);
    fn var_at(&self, idx: usize) -> &Arc<str>;
    fn note_not_enumerable(&mut self, idx: usize, source: String);
}

struct SingleVarTarget<'a> {
    var: &'a Arc<str>,
    candidates: &'a mut BTreeSet<Value>,
    not_enumerable: Option<String>,
}

impl CandidateTarget for SingleVarTarget<'_> {
    fn match_var(&self, name: &Arc<str>) -> Option<usize> {
        if name == self.var { Some(0) } else { None }
    }

    fn insert(&mut self, _idx: usize, val: Value) {
        self.candidates.insert(val);
    }

    fn var_at(&self, _idx: usize) -> &Arc<str> {
        self.var
    }

    fn note_not_enumerable(&mut self, _idx: usize, source: String) {
        self.not_enumerable.get_or_insert(source);
    }
}

struct AllVarsTarget<'a> {
    vars: &'a [Arc<str>],
    all_candidates: &'a mut [BTreeSet<Value>],
    not_enumerable: &'a mut [Option<String>],
}

impl CandidateTarget for AllVarsTarget<'_> {
    fn match_var(&self, name: &Arc<str>) -> Option<usize> {
        self.vars.iter().position(|v| v == name)
    }

    fn insert(&mut self, idx: usize, val: Value) {
        self.all_candidates[idx].insert(val);
    }

    fn var_at(&self, idx: usize) -> &Arc<str> {
        &self.vars[idx]
    }

    fn note_not_enumerable(&mut self, idx: usize, source: String) {
        self.not_enumerable[idx].get_or_insert(source);
    }
}

fn extract_indexed_prime(expr: &Expr) -> Option<(Arc<str>, Vec<Expr>)> {
    match expr {
        Expr::Prime(name) => Some((name.clone(), vec![])),
        Expr::FnApp(f, idx) => {
            let (name, mut path) = extract_indexed_prime(f)?;
            path.push(idx.as_ref().clone());
            Some((name, path))
        }
        Expr::RecordAccess(r, field) => {
            let (name, mut path) = extract_indexed_prime(r)?;
            path.push(Expr::Lit(Value::Str(field.clone())));
            Some((name, path))
        }
        Expr::TupleAccess(t, idx) => {
            let (name, mut path) = extract_indexed_prime(t)?;
            path.push(Expr::Lit(Value::Int(*idx as i64 + 1)));
            Some((name, path))
        }
        _ => None,
    }
}

fn try_indexed_prime_candidate<T: CandidateTarget>(
    prime_side: &Expr,
    value_side: &Expr,
    env: &mut Env,
    defs: &Definitions,
    target: &mut T,
) {
    if let Some((name, path)) = extract_indexed_prime(prime_side)
        && !path.is_empty()
        && let Some(idx) = target.match_var(&name)
    {
        let key_vals: Option<Vec<Value>> = path.iter().map(|p| eval(p, env, defs).ok()).collect();
        if let Some(keys) = key_vals
            && let Ok(new_val) = eval(value_side, env, defs)
            && let Some(current) = env.get(target.var_at(idx))
            && let Some(updated) = apply_update(current, &keys, new_val)
        {
            target.insert(idx, updated);
        }
    }
}

fn apply_update(base: &Value, keys: &[Value], new_val: Value) -> Option<Value> {
    if keys.is_empty() {
        return Some(new_val);
    }
    match base {
        Value::Fn(f) => {
            let key = &keys[0];
            if keys.len() == 1 {
                let mut new_f = f.as_ref().clone();
                new_f.insert(key.clone(), new_val);
                Some(Value::func(new_f))
            } else {
                let inner = f.get(key)?;
                let updated_inner = apply_update(inner, &keys[1..], new_val)?;
                let mut new_f = f.as_ref().clone();
                new_f.insert(key.clone(), updated_inner);
                Some(Value::func(new_f))
            }
        }
        Value::Record(rec) => {
            if let Value::Str(field) = &keys[0] {
                if keys.len() == 1 {
                    let mut new_rec = rec.as_ref().clone();
                    new_rec.insert(field.clone(), new_val);
                    Some(Value::record(new_rec))
                } else {
                    let inner = rec.get(field)?;
                    let updated_inner = apply_update(inner, &keys[1..], new_val)?;
                    let mut new_rec = rec.as_ref().clone();
                    new_rec.insert(field.clone(), updated_inner);
                    Some(Value::record(new_rec))
                }
            } else {
                None
            }
        }
        Value::Tuple(tup) => {
            if let Value::Int(idx) = &keys[0] {
                if *idx <= 0 || *idx as usize > tup.len() {
                    return None;
                }
                let idx = *idx as usize;
                if keys.len() == 1 {
                    let mut new_tup = tup.as_ref().clone();
                    new_tup[idx - 1] = new_val;
                    Some(Value::tuple(new_tup))
                } else {
                    let inner = tup.get(idx - 1)?;
                    let updated_inner = apply_update(inner, &keys[1..], new_val)?;
                    let mut new_tup = tup.as_ref().clone();
                    new_tup[idx - 1] = updated_inner;
                    Some(Value::tuple(new_tup))
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(crate) fn infer_candidates(
    next: &Expr,
    env: &mut Env,
    var: &Arc<str>,
    defs: &Definitions,
) -> Result<Vec<Value>> {
    #[cfg(feature = "profiling")]
    let _start = Instant::now();

    let mut candidates = BTreeSet::new();
    let mut target = SingleVarTarget {
        var,
        candidates: &mut candidates,
        not_enumerable: None,
    };
    collect_candidates_impl(next, env, defs, &mut target, &mut Vec::new())?;
    let not_enumerable = target.not_enumerable.take();

    if candidates.is_empty() {
        if let Some(source) = not_enumerable {
            return Err(EvalError::not_enumerable(var.clone(), source));
        }
        if let Some(current) = env.get(var) {
            candidates.insert(current.clone());
        }
    }

    let result = candidates.into_iter().collect();

    #[cfg(feature = "profiling")]
    PROFILING_STATS.with(|s| {
        let mut stats = s.borrow_mut();
        stats.infer_candidates_time_ns += _start.elapsed().as_nanos();
        stats.infer_candidates_calls += 1;
    });

    Ok(result)
}

pub(crate) fn infer_all_candidates(
    next: &Expr,
    env: &mut Env,
    vars: &[Arc<str>],
    defs: &Definitions,
) -> Result<Vec<Vec<Value>>> {
    #[cfg(feature = "profiling")]
    let _start = Instant::now();

    let mut all_candidates: Vec<BTreeSet<Value>> = vec![BTreeSet::new(); vars.len()];
    let mut not_enumerable: Vec<Option<String>> = vec![None; vars.len()];
    let mut target = AllVarsTarget {
        vars,
        all_candidates: &mut all_candidates,
        not_enumerable: &mut not_enumerable,
    };
    collect_candidates_impl(next, env, defs, &mut target, &mut Vec::new())?;

    for (i, var) in vars.iter().enumerate() {
        if !all_candidates[i].is_empty() {
            continue;
        }
        if let Some(source) = not_enumerable[i].take() {
            return Err(EvalError::not_enumerable(var.clone(), source));
        }
        if let Some(current) = env.get(var) {
            all_candidates[i].insert(current.clone());
        }
    }

    let result = all_candidates
        .into_iter()
        .map(|s| s.into_iter().collect())
        .collect();

    #[cfg(feature = "profiling")]
    PROFILING_STATS.with(|s| {
        let mut stats = s.borrow_mut();
        stats.infer_candidates_time_ns += _start.elapsed().as_nanos();
        stats.infer_candidates_calls += vars.len() as u64;
    });

    Ok(result)
}

pub(crate) fn action_needs_refinement(expr: &Expr, defs: &Definitions) -> bool {
    !candidate_sources_independent(expr, defs)
}

fn candidate_sources_independent(expr: &Expr, defs: &Definitions) -> bool {
    match expr {
        Expr::Eq(l, r) => match (l.as_ref(), r.as_ref()) {
            (Expr::Prime(_), _) => !contains_prime_ref(r, defs),
            (_, Expr::Prime(_)) => !contains_prime_ref(l, defs),
            _ => !contains_prime_ref(l, defs) && !contains_prime_ref(r, defs),
        },
        Expr::In(elem, set) => match elem.as_ref() {
            Expr::Prime(_) => !contains_prime_ref(set, defs),
            _ => !contains_prime_ref(elem, defs) && !contains_prime_ref(set, defs),
        },
        Expr::And(l, r) | Expr::Or(l, r) | Expr::Implies(l, r) | Expr::Equiv(l, r) => {
            candidate_sources_independent(l, defs) && candidate_sources_independent(r, defs)
        }
        Expr::Exists(_, domain, body) | Expr::Forall(_, domain, body) => {
            !contains_prime_ref(domain, defs) && candidate_sources_independent(body, defs)
        }
        Expr::If(cond, then_br, else_br) => {
            !contains_prime_ref(cond, defs)
                && candidate_sources_independent(then_br, defs)
                && candidate_sources_independent(else_br, defs)
        }
        Expr::Case(branches) => branches
            .iter()
            .all(|(g, r)| !contains_prime_ref(g, defs) && candidate_sources_independent(r, defs)),
        Expr::Let(_, binding, body) => {
            !contains_prime_ref(binding, defs) && candidate_sources_independent(body, defs)
        }
        Expr::LabeledAction(_, action) | Expr::DiamondAction(action, _) => {
            candidate_sources_independent(action, defs)
        }
        Expr::FnCall(name, args) => {
            args.iter().all(|a| !contains_prime_ref(a, defs))
                && match defs.get(name) {
                    Some((_, body)) => candidate_sources_independent(body, defs),
                    None => !contains_prime_ref(expr, defs),
                }
        }
        Expr::Unchanged(_) => true,
        _ => !contains_prime_ref(expr, defs),
    }
}

pub(crate) fn restore_env(env: &mut Env, saved: Vec<(Arc<str>, Option<Value>)>) {
    for (param, prev) in saved {
        match prev {
            Some(v) => env.insert(param, v),
            None => env.remove(&param),
        };
    }
}

pub(crate) fn bind_params(
    params: &[Arc<str>],
    args: &[Expr],
    env: &mut Env,
    defs: &Definitions,
) -> Vec<(Arc<str>, Option<Value>)> {
    let mut saved = Vec::new();
    for (param, arg) in params.iter().zip(args.iter()) {
        if let Ok(val) = eval(arg, env, defs) {
            let prev = env.insert(param.clone(), val);
            saved.push((param.clone(), prev));
        }
    }
    saved
}

/// The candidates of a call of an instance operator: `body` with `params` bound to
/// the values of `args` (evaluated with the caller's definitions), or with `args`
/// substituted when `body` primes a parameter. `defs` holds the caller's
/// definitions and those the body is read with.
fn collect_in_call<T: CandidateTarget>(
    params: &[Arc<str>],
    args: &[Expr],
    body: &Arc<Expr>,
    env: &mut Env,
    (caller_defs, defs): (&Definitions, &Definitions),
    target: &mut T,
    expanding: &mut Vec<Arc<str>>,
) -> Result<()> {
    if super::ast_utils::operator_primes_parameter(params, body, defs) {
        let bindings: Vec<(Arc<str>, Expr)> =
            params.iter().cloned().zip(args.iter().cloned()).collect();
        let applied = crate::substitution::substitute_expr(body, &bindings);
        return collect_candidates_impl(&applied, env, defs, target, expanding);
    }
    let saved = bind_params(params, args, env, caller_defs);
    let collected = collect_candidates_impl(body, env, defs, target, expanding);
    restore_env(env, saved);
    collected
}

/// `expanding` holds the operators whose bodies are being substituted into, so a
/// recursive operator called with a primed argument is expanded once rather than
/// without end.
fn collect_candidates_impl<T: CandidateTarget>(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
    target: &mut T,
    expanding: &mut Vec<Arc<str>>,
) -> Result<()> {
    match expr {
        Expr::Eq(l, r) => {
            if let Expr::Prime(name) = l.as_ref()
                && let Some(idx) = target.match_var(name)
                && let Ok(val) = eval(r, env, defs)
            {
                target.insert(idx, val);
            }
            if let Expr::Prime(name) = r.as_ref()
                && let Some(idx) = target.match_var(name)
                && let Ok(val) = eval(l, env, defs)
            {
                target.insert(idx, val);
            }
            try_indexed_prime_candidate(l, r, env, defs, target);
            try_indexed_prime_candidate(r, l, env, defs, target);
        }

        Expr::In(elem, set) => {
            if let Expr::Prime(name) = elem.as_ref()
                && let Some(idx) = target.match_var(name)
            {
                match eval_set(set, env, defs) {
                    Ok(s) => {
                        for val in s {
                            target.insert(idx, val);
                        }
                    }
                    Err(e) => {
                        let source = format!("{}' \\in <set>: {}", name, e.short_description());
                        target.note_not_enumerable(idx, source);
                    }
                }
            }
        }

        Expr::And(l, r) | Expr::Or(l, r) | Expr::Implies(l, r) | Expr::Equiv(l, r) => {
            if contains_prime_ref(l, defs) {
                collect_candidates_impl(l, env, defs, target, expanding)?;
            }
            if contains_prime_ref(r, defs) {
                collect_candidates_impl(r, env, defs, target, expanding)?;
            }
        }

        Expr::Exists(bound, domain, body) | Expr::Forall(bound, domain, body) => {
            if contains_prime_ref(body, defs)
                && let Ok(dom) = eval_set(domain, env, defs)
            {
                let bound = bound.clone();
                let prev = env.get(&bound).cloned();
                for val in dom {
                    env.insert(bound.clone(), val);
                    collect_candidates_impl(body, env, defs, target, expanding)?;
                }
                match prev {
                    Some(v) => env.insert(bound, v),
                    None => env.remove(&bound),
                };
            }
        }

        Expr::If(_, then_br, else_br) => {
            collect_candidates_impl(then_br, env, defs, target, expanding)?;
            collect_candidates_impl(else_br, env, defs, target, expanding)?;
        }

        Expr::Case(branches) => {
            for (_, result) in branches {
                collect_candidates_impl(result, env, defs, target, expanding)?;
            }
        }

        Expr::Let(bound, binding, body)
            if let Some((params, op_body)) = super::ast_utils::let_definition(binding) =>
        {
            let mut local_defs = defs.clone();
            local_defs.insert(bound.clone(), (params, Arc::new(op_body.clone())));
            collect_candidates_impl(body, env, &local_defs, target, expanding)?;
        }

        Expr::Let(bound, binding, body)
            if contains_prime_ref(binding, defs)
                || super::ast_utils::is_operator_reference(binding, env, defs) =>
        {
            let applied =
                crate::substitution::substitute_expr(body, &[(bound.clone(), (**binding).clone())]);
            collect_candidates_impl(&applied, env, defs, target, expanding)?;
        }

        Expr::Let(bound, binding, body) => {
            if let Ok(val) = eval(binding, env, defs) {
                let bound = bound.clone();
                let prev = env.insert(bound.clone(), val);
                collect_candidates_impl(body, env, defs, target, expanding)?;
                match prev {
                    Some(v) => env.insert(bound, v),
                    None => env.remove(&bound),
                };
            }
        }

        Expr::Unchanged(vars) => {
            let expanded = super::core::expand_unchanged_vars(vars, defs);
            for var in &expanded {
                if let Some(idx) = target.match_var(var)
                    && let Some(current) = env.get(var)
                {
                    target.insert(idx, current.clone());
                }
            }
        }

        Expr::Var(name) => {
            if let Some((params, body)) = defs.get(name)
                && params.is_empty()
                && !expanding.contains(name)
                && contains_prime_ref(body, defs)
            {
                expanding.push(name.clone());
                let collected = collect_candidates_impl(body, env, defs, target, expanding);
                expanding.pop();
                collected?;
            }
        }

        Expr::FnCall(name, args) => {
            if let Some((params, body)) = defs.get(name)
                && params.len() == args.len()
            {
                if (args.iter().any(|arg| {
                    contains_prime_ref(arg, defs)
                        || super::ast_utils::is_operator_reference(arg, env, defs)
                }) || super::ast_utils::operator_primes_parameter(params, body, defs))
                    && !expanding.contains(name)
                {
                    let bindings: Vec<(Arc<str>, Expr)> =
                        params.iter().cloned().zip(args.iter().cloned()).collect();
                    let applied = crate::substitution::substitute_expr(body, &bindings);
                    expanding.push(name.clone());
                    let collected = collect_candidates_impl(&applied, env, defs, target, expanding);
                    expanding.pop();
                    collected?;
                } else if contains_prime_ref(body, defs) {
                    let params: Vec<Arc<str>> = params.clone();
                    let saved = bind_params(&params, args, env, defs);
                    collect_candidates_impl(body, env, defs, target, expanding)?;
                    restore_env(env, saved);
                }
            }
        }

        Expr::LabeledAction(_, action) | Expr::DiamondAction(action, _) => {
            collect_candidates_impl(action, env, defs, target, expanding)?;
        }

        Expr::QualifiedCall(instance_expr, op, args) => {
            use super::global_state::{PARAMETERIZED_INSTANCES, RESOLVED_INSTANCES};

            match instance_expr.as_ref() {
                Expr::Var(instance_name) => {
                    RESOLVED_INSTANCES.with(|inst_ref| -> Result<()> {
                        let instances = inst_ref.borrow();
                        if let Some(instance_defs) = instances.get(instance_name)
                            && let Some((params, body)) = instance_defs.get(op)
                            && params.len() == args.len()
                            && contains_prime_ref(body, defs)
                        {
                            let merged_defs = super::with_instance_definitions(
                                defs,
                                instance_name,
                                instance_defs,
                            );
                            collect_in_call(
                                params,
                                args,
                                body,
                                env,
                                (defs, &merged_defs),
                                target,
                                expanding,
                            )?;
                        }
                        Ok(())
                    })?;
                }
                Expr::FnCall(instance_name, instance_args) => {
                    PARAMETERIZED_INSTANCES.with(|inst_ref| -> Result<()> {
                        let instances = inst_ref.borrow();
                        if let Some(param_inst) = instances.get(instance_name)
                            && instance_args.len() == param_inst.params.len()
                        {
                            let vars = super::global_state::state_vars_in_scope();
                            let inst_args = super::instance_arguments(
                                instance_args,
                                env,
                                defs,
                                vars.as_deref(),
                            );
                            {
                                let instance_defs = super::resolve_parameterized_defs_symbolic(
                                    param_inst, inst_args,
                                );
                                let scoped = crate::ast::instance_key(instance_name, op);

                                if let Some((params, body)) = instance_defs.get(&scoped)
                                    && params.len() == args.len()
                                {
                                    let merged_defs = super::with_instance_definitions(
                                        defs,
                                        instance_name,
                                        &instance_defs,
                                    );
                                    collect_in_call(
                                        params,
                                        args,
                                        body,
                                        env,
                                        (defs, &merged_defs),
                                        target,
                                        expanding,
                                    )?;
                                }
                            }
                        }
                        Ok(())
                    })?;
                }
                _ => {}
            }
        }

        _ => {}
    }
    Ok(())
}
