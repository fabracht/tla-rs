use super::Definitions;
use super::ast_utils::infix_call;
use super::contains_prime_ref;
use super::core::eval;
use super::error::{EvalError, Result};
#[cfg(feature = "profiling")]
use super::global_state::PROFILING_STATS;
use super::global_state::note_enumeration_refused;
use super::helpers::eval_elements;
use super::infinite_sets::is_infinite;
use crate::ast::{Env, Expr, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
#[cfg(feature = "profiling")]
use std::time::Instant;

trait CandidateTarget {
    fn match_var(&self, name: &Arc<str>) -> Option<usize>;
    /// The index of the state variable `expr` assigns when it is primed
    /// ([`super::walk::primed_variable`]).
    fn primed_var(&self, expr: &Expr, defs: &Definitions) -> Option<usize>;
    fn insert(&mut self, idx: usize, val: Value);
    fn var_at(&self, idx: usize) -> &Arc<str>;
    fn note_not_enumerable(&mut self, idx: usize, source: String);
    /// The first error raised where TLC may reach it, kept until the guards
    /// above it decide whether TLC does (see [`collect_behind_guards`]).
    fn pending_error(&mut self) -> &mut Option<EvalError>;
    fn given(&mut self) -> &mut Given;
}

/// What the conjunctions around an expression give a value, `x' = e` or `x' \in S`: a subset
/// relation of such a variable is only a condition, and its subsets are not listed.
#[derive(Default)]
struct Given {
    variables: Vec<usize>,
    /// The address of the side of a conjunction entered last. What its conjuncts give is
    /// among the `variables` when it is a conjunction in turn.
    side: Option<usize>,
}

impl Given {
    fn enter_side(&mut self, side: &Expr) {
        self.side = Some(std::ptr::from_ref(side).addr());
    }

    fn is_side(&self, expr: &Expr) -> bool {
        self.side == Some(std::ptr::from_ref(expr).addr())
    }
}

/// Adds the variables that a conjunct of `expr` gives a value: `x' = e` where `e` has one here,
/// which it has not when it reads the next value of another variable.
fn add_given<T: CandidateTarget>(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
    target: &T,
    given: &mut Vec<usize>,
) {
    match expr {
        Expr::And(l, r) => {
            add_given(l, env, defs, target, given);
            add_given(r, env, defs, target, given);
        }
        Expr::LabeledAction(_, labeled) => add_given(labeled, env, defs, target, given),
        Expr::Eq(l, r) => {
            for (assigned, value) in [(l, r), (r, l)] {
                let variable = target.primed_var(assigned, defs);
                given.extend(variable.filter(|_| eval(value, env, defs).is_ok()));
            }
        }
        Expr::In(elem, set) => {
            let variable = target.primed_var(elem, defs);
            given.extend(variable.filter(|_| eval_elements(set, env, defs).is_ok()));
        }
        _ => {}
    }
}

/// Whether `expr` has a subset relation, also through the definitions it uses.
fn has_subset_relation(expr: &Expr, defs: &Definitions) -> bool {
    super::ast_utils::refers_through_definitions(expr, defs, &|part| {
        matches!(part, Expr::Subset(..))
    })
}

struct AllVarsTarget<'a> {
    vars: &'a [Arc<str>],
    all_candidates: &'a mut [BTreeSet<Value>],
    not_enumerable: &'a mut [Option<String>],
    pending_error: Option<EvalError>,
    given: Given,
}

impl CandidateTarget for AllVarsTarget<'_> {
    fn match_var(&self, name: &Arc<str>) -> Option<usize> {
        self.vars.iter().position(|v| v == name)
    }

    fn primed_var(&self, expr: &Expr, defs: &Definitions) -> Option<usize> {
        super::walk::primed_variable(expr, self.vars, defs).and_then(|name| self.match_var(&name))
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

    fn pending_error(&mut self) -> &mut Option<EvalError> {
        &mut self.pending_error
    }

    fn given(&mut self) -> &mut Given {
        &mut self.given
    }
}

/// The part `base` of an indexed access as [`extract_indexed_prime`] gives it. An entry of a
/// definition that stands for a next value, without a prime of its own, is only compared.
fn indexed_base<T: CandidateTarget>(
    base: &Expr,
    defs: &Definitions,
    target: &T,
) -> Option<(usize, Vec<Expr>)> {
    let (name, path) = extract_indexed_prime(base, defs, target)?;
    (!path.is_empty() || super::walk::is_primed(base)).then_some((name, path))
}

fn extract_indexed_prime<T: CandidateTarget>(
    expr: &Expr,
    defs: &Definitions,
    target: &T,
) -> Option<(usize, Vec<Expr>)> {
    match expr {
        Expr::FnApp(f, idx) => {
            let (name, mut path) = indexed_base(f, defs, target)?;
            path.push(idx.as_ref().clone());
            Some((name, path))
        }
        Expr::RecordAccess(r, field) => {
            let (name, mut path) = indexed_base(r, defs, target)?;
            path.push(Expr::Lit(Value::Str(field.clone())));
            Some((name, path))
        }
        Expr::TupleAccess(t, idx) => {
            let (name, mut path) = indexed_base(t, defs, target)?;
            path.push(Expr::Lit(Value::Int(*idx as i64 + 1)));
            Some((name, path))
        }
        other => target.primed_var(other, defs).map(|idx| (idx, Vec::new())),
    }
}

/// The candidates of every primed variable in `next`, none for one it does not
/// assign. With `strict`, an evaluation error that TLC would raise while
/// generating the successors of the current state is returned (see [`collect_candidates_impl`]); without it,
/// every error only means a subexpression gives no candidate.
pub(crate) fn infer_all_candidates(
    next: &Expr,
    env: &mut Env,
    vars: &[Arc<str>],
    defs: &Definitions,
    strict: bool,
) -> Result<Vec<Vec<Value>>> {
    #[cfg(feature = "profiling")]
    let _start = Instant::now();

    let mut all_candidates: Vec<BTreeSet<Value>> = vec![BTreeSet::new(); vars.len()];
    let mut not_enumerable: Vec<Option<String>> = vec![None; vars.len()];
    let mut target = AllVarsTarget {
        vars,
        all_candidates: &mut all_candidates,
        not_enumerable: &mut not_enumerable,
        pending_error: None,
        given: Given::default(),
    };
    collect_candidates_impl(next, env, defs, &mut target, &mut Vec::new(), strict)?;
    if let Some(error) = target.pending_error.take() {
        return Err(error);
    }

    for (i, var) in vars.iter().enumerate() {
        if all_candidates[i].is_empty()
            && let Some(source) = not_enumerable[i].take()
        {
            return Err(EvalError::not_enumerable(var.clone(), source));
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

/// How the candidates of the next values depend on each other. Variables are given by their
/// position.
#[derive(Default)]
pub(crate) struct CandidateDependencies {
    /// The variables whose next values decide a candidate of another.
    pub(crate) read: BTreeSet<usize>,
    /// The variables that `x' = y'` gives each other's candidates.
    pub(crate) copied: BTreeSet<(usize, usize)>,
}

impl CandidateDependencies {
    /// The variables whose candidates another's depend on.
    pub(crate) fn variables(&self) -> impl Iterator<Item = usize> + '_ {
        let copied = self.copied.iter().flat_map(|&(left, right)| [left, right]);
        self.read.iter().copied().chain(copied)
    }
}

/// How candidates in `action` depend on the next values of `vars`: a variable is read in the value, set or index that [`collect_candidates_impl`] evaluates for one, or
/// in the domain, argument or `LET` value it binds on the way. A conjunct that gives no
/// candidate (`a' < b'`) adds none.
pub(crate) fn candidate_dependencies(
    action: &Expr,
    vars: &[Arc<str>],
    defs: &Definitions,
) -> CandidateDependencies {
    let mut sources = CandidateSources {
        vars,
        defs,
        found: CandidateDependencies::default(),
        expanded: BTreeSet::new(),
        next_values: BTreeMap::new(),
        is_outdated: false,
    };
    loop {
        sources.visit(action);
        if !sources.is_outdated {
            return sources.found;
        }
        sources.is_outdated = false;
        sources.expanded.clear();
    }
}

struct CandidateSources<'a> {
    vars: &'a [Arc<str>],
    defs: &'a Definitions,
    found: CandidateDependencies,
    /// The definitions whose bodies are visited already.
    expanded: BTreeSet<Arc<str>>,
    /// The variables whose next values the expression holds that a parameter or a `LET` name
    /// stands for, by the name only.
    next_values: BTreeMap<Arc<str>, BTreeSet<usize>>,
    /// Whether a name was found to stand for more after a definition was visited, whose body can
    /// read that name or one that stands for it.
    is_outdated: bool,
}

impl CandidateSources<'_> {
    fn visit(&mut self, expr: &Expr) {
        match expr {
            Expr::Eq(l, r) => {
                self.visit_assignment(l, r);
                self.visit_assignment(r, l);
            }
            Expr::In(elem, set) => self.visit_assignment(elem, set),
            Expr::Subset(part, whole) => {
                self.visit_assignment(part, &Expr::Powerset(whole.clone()));
            }
            Expr::And(l, r) | Expr::Or(l, r) | Expr::Implies(l, r) | Expr::Equiv(l, r) => {
                self.visit(l);
                self.visit(r);
            }
            Expr::Exists(_, domain, body) | Expr::Forall(_, domain, body) => {
                self.add(domain);
                self.visit(body);
            }
            Expr::If(_, then_br, else_br) => {
                self.visit(then_br);
                self.visit(else_br);
            }
            Expr::Case(branches) => branches.iter().for_each(|(_, result)| self.visit(result)),
            Expr::Let(name, binding, body) => {
                if super::ast_utils::let_definition(binding).is_some() {
                    self.add(binding);
                }
                self.bind(name, binding);
                self.visit(body);
            }
            Expr::LabeledAction(_, action) | Expr::DiamondAction(action, _) => self.visit(action),
            Expr::Var(name) if self.defs.contains_key(name) => self.visit_definition(name),
            Expr::FnCall(name, args) if let Some((params, _)) = self.defs.get(name) => {
                for arg in args {
                    if self.is_operator(arg) {
                        self.add(arg);
                    }
                }
                for (param, arg) in params.iter().zip(args) {
                    self.bind(param, arg);
                }
                self.visit_definition(name);
            }
            Expr::CustomOp(name, left, right)
                if contains_prime_ref(expr, self.defs)
                    || !self.held_next_values(expr).is_empty() =>
            {
                self.visit(&infix_call(name, left, right));
            }
            Expr::Var(_) | Expr::FnCall(..) | Expr::QualifiedCall(..) => self.add(expr),
            _ => {}
        }
    }

    fn visit_definition(&mut self, name: &Arc<str>) {
        let Some((params, body)) = self.defs.get(name) else {
            return;
        };
        let assigns = contains_prime_ref(body, self.defs)
            || params
                .iter()
                .any(|param| self.next_values.contains_key(param));
        if assigns && self.expanded.insert(name.clone()) {
            self.visit(body);
        }
    }

    /// Notes what `bound`, which `name` stands for, holds.
    fn bind(&mut self, name: &Arc<str>, bound: &Expr) {
        let held = self.held_next_values(bound);
        if held.is_empty() {
            return;
        }
        let known = self.next_values.entry(name.clone()).or_default();
        let count = known.len();
        known.extend(held);
        self.is_outdated |= known.len() > count && !self.expanded.is_empty();
    }

    /// Whether `argument` is an operator, a `LAMBDA` or the name of a definition with
    /// parameters.
    fn is_operator(&self, argument: &Expr) -> bool {
        match argument {
            Expr::Lambda(..) => true,
            Expr::Var(name) => self
                .defs
                .get(name)
                .is_some_and(|(params, _)| !params.is_empty()),
            _ => false,
        }
    }

    /// Adds what `source` reads if `assigned` can be a primed variable, or a part of one with
    /// the indices that say which. A parameter or a `LET` name can stand for one, and so can
    /// a call of an operator with one as an argument.
    fn visit_assignment(&mut self, assigned: &Expr, source: &Expr) {
        if let (Some(left), Some(right)) = (self.next_value(assigned), self.next_value(source)) {
            self.found.copied.insert((left, right));
            return;
        }
        let mut indices = Vec::new();
        let mut base = assigned;
        loop {
            base = match base {
                Expr::FnApp(function, index) => {
                    indices.push(index.as_ref());
                    function
                }
                Expr::RecordAccess(record, _) => record,
                Expr::TupleAccess(tuple, _) => tuple,
                _ => break,
            };
        }
        let can_be_primed = match base {
            Expr::Prime(_) => true,
            Expr::Var(name) => self.next_values.contains_key(name),
            Expr::FnCall(name, _) if !self.defs.contains_key(name) => {
                !self.held_next_values(base).is_empty()
            }
            Expr::Let(..) => !self.held_next_values(base).is_empty(),
            _ => crate::substitution::primed_call(base).is_some(),
        } || self.next_value(assigned).is_some();
        if can_be_primed {
            self.add(source);
            indices.into_iter().for_each(|index| self.add(index));
        }
    }

    /// The variable whose next value `expr` is.
    fn next_value(&self, expr: &Expr) -> Option<usize> {
        let name = super::walk::primed_variable(expr, self.vars, self.defs)?;
        self.vars.iter().position(|var| *var == name)
    }

    /// Adds the variables whose next values `source` reads.
    fn add(&mut self, source: &Expr) {
        let held = self.held_next_values(source);
        self.found.read.extend(held);
    }

    /// The variables whose next values the names stand for that `instance`, one a `LET`
    /// declares, reads in its `WITH`.
    fn held_by_instance(&self, instance: &Expr) -> BTreeSet<usize> {
        let (Expr::Var(alias) | Expr::FnCall(alias, _)) = instance else {
            return BTreeSet::new();
        };
        if !crate::ast::is_let_instance_alias(alias) {
            return BTreeSet::new();
        }
        self.next_values
            .iter()
            .filter(|(name, _)| super::ast_utils::instance_reads(alias, name))
            .flat_map(|(_, held)| held.iter().copied())
            .collect()
    }

    /// The variables whose next values `source` reads, all of them when its text does not
    /// show which. An operator given as an argument reads those of its body.
    fn held_next_values(&self, source: &Expr) -> BTreeSet<usize> {
        let by_name = std::cell::RefCell::new(BTreeSet::new());
        if !self.next_values.is_empty() {
            super::ast_utils::visit_subexpressions(source, &|part| {
                match part {
                    Expr::Var(name) | Expr::FnCall(name, _) | Expr::CustomOp(name, ..) => {
                        by_name
                            .borrow_mut()
                            .extend(self.next_values.get(name).into_iter().flatten());
                    }
                    Expr::QualifiedCall(instance, ..) => {
                        by_name.borrow_mut().extend(self.held_by_instance(instance));
                    }
                    _ => {}
                }
                false
            });
        }
        let mut held = by_name.into_inner();
        let is_operator = matches!(source, Expr::Var(_)) && self.is_operator(source);
        if !is_operator && !contains_prime_ref(source, self.defs) {
            return held;
        }
        let primed: Option<BTreeSet<usize>> = super::ast_utils::names_read(source, self.defs)
            .and_then(|names| {
                names
                    .iter()
                    .filter_map(|name| name.strip_suffix('\''))
                    .map(|name| self.vars.iter().position(|var| var.as_ref() == name))
                    .collect()
            });
        match primed {
            Some(primed) if is_operator || !primed.is_empty() => held.extend(primed),
            _ => held.extend(0..self.vars.len()),
        }
        held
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

/// Binds each parameter whose argument evaluates; the others stay unbound, as
/// an argument is evaluated only where its parameter is used.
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

/// The value a primed variable takes from `x' = value_side`: an error is kept
/// pending in `target` when the equation is reached and `value_side` primes no
/// variable.
fn assigned_value<T: CandidateTarget>(
    value_side: &Expr,
    env: &mut Env,
    defs: &Definitions,
    reached: bool,
    target: &mut T,
) -> Option<Value> {
    match eval(value_side, env, defs) {
        Ok(value) => Some(value),
        Err(error) => {
            if reached && !contains_prime_ref(value_side, defs) {
                target.pending_error().get_or_insert(error);
            }
            None
        }
    }
}

/// Whether TLC may take a branch behind `guards`: evaluated in order, each guard
/// gives the truth paired with it. A guard that primes a variable, or whose
/// evaluation could be observed, is not evaluated and counts as taking the
/// branch, so that the walker judges the error behind it; the error of a guard
/// evaluated is returned.
fn branch_taken(guards: &[(&Expr, bool)], env: &mut Env, defs: &Definitions) -> Result<bool> {
    for &(guard, taken_when) in guards {
        if contains_prime_ref(guard, defs)
            || super::ast_utils::evaluation_is_observable(guard, defs)
        {
            continue;
        }
        if super::helpers::eval_bool(guard, env, defs)? != taken_when {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The candidates of `branch`, which TLC reaches when the branch it sits in is
/// reached and `guards` take it. `branch` is collected once, as without the
/// check, with its guards taken to hold; an error it raises is kept pending,
/// and only then are the guards evaluated: it stays pending when they take the
/// branch and is dropped when they do not. A guard's own error takes its place.
/// So the check evaluates nothing in `branch` and no guard more often.
fn collect_behind_guards<T: CandidateTarget>(
    guards: &[(&Expr, bool)],
    branch: &Expr,
    env: &mut Env,
    defs: &Definitions,
    target: &mut T,
    expanding: &mut Vec<Arc<str>>,
    reached: bool,
) -> Result<()> {
    let outer = target.pending_error().take();
    collect_candidates_impl(branch, env, defs, target, expanding, reached)?;
    let kept = match target.pending_error().take() {
        Some(error) => match branch_taken(guards, env, defs) {
            Ok(true) => Some(error),
            Ok(false) => None,
            Err(guard_error) => Some(guard_error),
        },
        None => None,
    };
    *target.pending_error() = outer.or(kept);
    Ok(())
}

/// A call of an instance operator: its parameters, the arguments it is called
/// with and its body.
struct InstanceCall<'a> {
    params: &'a [Arc<str>],
    args: &'a [Expr],
    body: &'a Arc<Expr>,
}

/// Whether one of `args` is a primed variable, or a part of one (`x'[i]`).
fn passes_primed_variable<T: CandidateTarget>(
    args: &[Expr],
    defs: &Definitions,
    target: &T,
) -> bool {
    args.iter()
        .any(|arg| extract_indexed_prime(arg, defs, target).is_some())
}

/// The candidates of a call of an instance operator: `body` with `params` bound to
/// the values of `args` (evaluated with the caller's definitions), or with `args`
/// substituted when `body` primes a parameter, an argument is a primed variable that `body`
/// can assign (`I!Set(x')` with `Set(v) == v = 1`) or an argument is an operator the body
/// applies (`I!Act(Step)`). `defs` holds the caller's
/// definitions and those the body is read with.
fn collect_in_call<T: CandidateTarget>(
    InstanceCall { params, args, body }: InstanceCall<'_>,
    env: &mut Env,
    (caller_defs, defs): (&Definitions, &Definitions),
    target: &mut T,
    expanding: &mut Vec<Arc<str>>,
    reached: bool,
) -> Result<()> {
    if super::ast_utils::instance_call_passes_operator(args, env, caller_defs)
        || passes_primed_variable(args, caller_defs, target)
        || super::ast_utils::operator_primes_parameter(params, body, defs)
    {
        let args = super::walk::arguments_of_call(params, body, args, env, (caller_defs, defs));
        let bindings: Vec<(Arc<str>, Expr)> =
            params.iter().cloned().zip(args.iter().cloned()).collect();
        let applied = crate::substitution::applied(body, &bindings);
        return collect_candidates_impl(&applied, env, defs, target, expanding, reached);
    }
    let saved = bind_params(params, args, env, caller_defs);
    let all_bound = saved.len() == params.len();
    let collected =
        collect_candidates_impl(body, env, defs, target, expanding, reached && all_bound);
    restore_env(env, saved);
    collected
}

/// `expanding` holds the operators whose bodies are being substituted into, so a
/// recursive operator called with a primed argument is expanded once rather than
/// without end.
///
/// `expr` is *reached* when TLC evaluates it while generating the successors of
/// the current state: every conjunct before it on its path holds, every `IF`/`CASE`
/// guard and `=>` antecedent above it selects it (one that is primed is taken to), and
/// every operator parameter it may read is bound. A `LET` whose
/// value fails is lazy, as in TLC: a body that does not read the name is
/// collected, one that does gives no candidate. An evaluation error in the
/// unprimed value of a reached `x' = value` is the spec's own error and is kept
/// pending in `target`. Anywhere else an error only means the
/// expression gives no candidate, since the primed variables it reads are not
/// bound yet or are bound to candidates of other branches. With `reached`, the
/// guards below are taken to hold until an error says otherwise (see
/// [`collect_behind_guards`]); the collection never stops or repeats for it.
fn collect_candidates_impl<T: CandidateTarget>(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
    target: &mut T,
    expanding: &mut Vec<Arc<str>>,
    reached: bool,
) -> Result<()> {
    match expr {
        Expr::Eq(l, r) => {
            if let Some(idx) = target.primed_var(l, defs)
                && let Some(val) = assigned_value(r, env, defs, reached, target)
            {
                target.insert(idx, val);
            }
            if let Some(idx) = target.primed_var(r, defs)
                && let Some(val) = assigned_value(l, env, defs, reached, target)
            {
                target.insert(idx, val);
            }
        }

        Expr::In(elem, set) => {
            if let Some(idx) = target.primed_var(elem, defs) {
                match eval_elements(set, env, defs) {
                    Ok(s) => {
                        for val in s {
                            target.insert(idx, val);
                        }
                    }
                    Err(e) => {
                        let name = target.var_at(idx);
                        let source = format!("{name}' \\in <set>: {}", e.short_description());
                        target.note_not_enumerable(idx, source);
                    }
                }
            } else if extract_indexed_prime(elem, defs, target).is_some()
                && eval(set, env, defs).is_ok_and(|set| is_infinite(&set))
            {
                note_enumeration_refused();
            }
        }

        Expr::Subset(part, whole)
            if let Some(idx) = target.primed_var(part, defs)
                && !target.given().variables.contains(&idx) =>
        {
            let member = Expr::In(part.clone(), Box::new(Expr::Powerset(whole.clone())));
            collect_candidates_impl(&member, env, defs, target, expanding, reached)?;
        }

        Expr::And(..) if !target.given().is_side(expr) && has_subset_relation(expr, defs) => {
            let count = target.given().variables.len();
            let mut variables = Vec::new();
            add_given(expr, env, defs, target, &mut variables);
            target.given().variables.extend(variables);
            target.given().enter_side(expr);
            let collected = collect_candidates_impl(expr, env, defs, target, expanding, reached);
            target.given().variables.truncate(count);
            collected?;
        }

        Expr::And(l, r) | Expr::Or(l, r) | Expr::Implies(l, r) | Expr::Equiv(l, r) => {
            let sides_reached = reached && !matches!(expr, Expr::Equiv(..));
            let is_conjunction = matches!(expr, Expr::And(..));
            if contains_prime_ref(l, defs) {
                if is_conjunction {
                    target.given().enter_side(l);
                }
                collect_candidates_impl(l, env, defs, target, expanding, sides_reached)?;
            }
            if contains_prime_ref(r, defs) {
                if is_conjunction {
                    target.given().enter_side(r);
                }
                let guards: &[(&Expr, bool)] = match expr {
                    Expr::Or(..) => &[],
                    _ => &[(l, true)],
                };
                collect_behind_guards(guards, r, env, defs, target, expanding, sides_reached)?;
            }
        }

        Expr::Exists(bound, domain, body) | Expr::Forall(bound, domain, body) => {
            if contains_prime_ref(body, defs)
                && let Ok(dom) = eval_elements(domain, env, defs)
            {
                let body_reached = reached && matches!(expr, Expr::Exists(..));
                let prev = env.get(bound).cloned();
                let collected = dom.into_iter().try_for_each(|val| {
                    env.insert(bound.clone(), val);
                    collect_candidates_impl(body, env, defs, target, expanding, body_reached)
                });
                restore_env(env, vec![(bound.clone(), prev)]);
                collected?;
            }
        }

        Expr::If(condition, then_br, else_br) => {
            for (taken_when, branch) in [(true, then_br), (false, else_br)] {
                collect_behind_guards(
                    &[(condition, taken_when)],
                    branch,
                    env,
                    defs,
                    target,
                    expanding,
                    reached,
                )?;
            }
        }

        Expr::Case(branches) => {
            for (index, (guard, result)) in branches.iter().enumerate() {
                let guards: Vec<(&Expr, bool)> = branches[..index]
                    .iter()
                    .map(|(earlier, _)| (earlier, false))
                    .chain(std::iter::once((guard, true)))
                    .collect();
                collect_behind_guards(&guards, result, env, defs, target, expanding, reached)?;
            }
        }

        Expr::Let(bound, binding, body)
            if let Some((params, op_body)) = super::ast_utils::let_definition(binding) =>
        {
            let mut local_defs = defs.clone();
            local_defs.insert(bound.clone(), (params, Arc::new(op_body.clone())));
            collect_candidates_impl(body, env, &local_defs, target, expanding, reached)?;
        }

        Expr::Let(bound, binding, body)
            if let Some(operator) =
                super::ast_utils::operator_read_by_instance(bound, binding, body, env, defs) =>
        {
            let named = Expr::Let(bound.clone(), Box::new(operator), body.clone());
            collect_candidates_impl(&named, env, defs, target, expanding, reached)?;
        }

        Expr::Let(bound, binding, body)
            if contains_prime_ref(binding, defs)
                || super::ast_utils::is_operator_reference(binding, env, defs)
                || super::ast_utils::let_reaches_primed(bound, binding, body, defs) =>
        {
            super::core::let_substituted(bound, binding, body, env, defs, |body, env, defs| {
                collect_candidates_impl(body, env, defs, target, expanding, reached)
            })?;
        }

        Expr::Let(bound, binding, body) => match eval(binding, env, defs) {
            Ok(val) => {
                let prev = env.insert(bound.clone(), val);
                let collected =
                    collect_candidates_impl(body, env, defs, target, expanding, reached);
                restore_env(env, vec![(bound.clone(), prev)]);
                collected?;
            }
            Err(_)
                if !super::ast_utils::refers_through_definitions(
                    body,
                    &Definitions::new(),
                    &|node| matches!(node, Expr::Var(name) | Expr::Prime(name) if name == bound),
                ) =>
            {
                collect_candidates_impl(body, env, defs, target, expanding, reached)?;
            }
            Err(error)
                if !matches!(error, EvalError::UndefinedVar { .. })
                    && crate::substitution::is_read_by_instance(bound, body) =>
            {
                let shadowed = env.remove(bound);
                let collected =
                    super::core::with_unevaluated(bound, binding, error, defs, |defs| {
                        collect_candidates_impl(body, env, defs, target, expanding, reached)
                    });
                restore_env(env, vec![(bound.clone(), shadowed)]);
                collected?;
            }
            Err(error) if !matches!(error, EvalError::UndefinedVar { .. }) => {
                let held = super::global_state::deferred_error_name(bound);
                let deferred = crate::substitution::substitute_expr(
                    body,
                    &[(bound.clone(), Expr::Var(held.clone()))],
                );
                super::global_state::with_deferred_errors(vec![(held, error)], || {
                    collect_candidates_impl(&deferred, env, defs, target, expanding, reached)
                })?;
            }
            Err(_) => {}
        },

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
                let collected =
                    collect_candidates_impl(body, env, defs, target, expanding, reached);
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
                    let args =
                        super::walk::arguments_of_call(params, body, args, env, (defs, defs));
                    let bindings: Vec<(Arc<str>, Expr)> =
                        params.iter().cloned().zip(args.iter().cloned()).collect();
                    let applied = crate::substitution::applied(body, &bindings);
                    expanding.push(name.clone());
                    let collected =
                        collect_candidates_impl(&applied, env, defs, target, expanding, reached);
                    expanding.pop();
                    collected?;
                } else if contains_prime_ref(body, defs) {
                    let params: Vec<Arc<str>> = params.clone();
                    let saved = bind_params(&params, args, env, defs);
                    let body_reached = reached && saved.len() == params.len();
                    let collected =
                        collect_candidates_impl(body, env, defs, target, expanding, body_reached);
                    restore_env(env, saved);
                    collected?;
                }
            }
        }

        Expr::CustomOp(name, left, right) if contains_prime_ref(expr, defs) => {
            let call = infix_call(name, left, right);
            collect_candidates_impl(&call, env, defs, target, expanding, reached)?;
        }

        Expr::LabeledAction(_, action) | Expr::DiamondAction(action, _) => {
            collect_candidates_impl(action, env, defs, target, expanding, reached)?;
        }

        Expr::QualifiedCall(instance_expr, op, args) => {
            use super::global_state::{PARAMETERIZED_INSTANCES, RESOLVED_INSTANCES};

            match instance_expr.as_ref() {
                Expr::Var(instance_name) => {
                    let called = RESOLVED_INSTANCES.with(|inst_ref| {
                        let instances = inst_ref.borrow();
                        let instance_defs = instances.get(instance_name)?;
                        let (params, body) = instance_defs.get(op)?;
                        (params.len() == args.len()).then(|| {
                            let merged_defs = super::with_instance_definitions(
                                defs,
                                instance_name,
                                instance_defs,
                            );
                            (params.clone(), body.clone(), merged_defs)
                        })
                    });
                    if let Some((params, body, merged_defs)) = called
                        && (contains_prime_ref(&body, defs)
                            || passes_primed_variable(args, defs, target)
                            || super::ast_utils::instance_call_passes_operator(args, env, defs))
                    {
                        collect_in_call(
                            InstanceCall {
                                params: &params,
                                args,
                                body: &body,
                            },
                            env,
                            (defs, &merged_defs),
                            target,
                            expanding,
                            reached,
                        )?;
                    }
                }
                Expr::FnCall(instance_name, instance_args) => {
                    let takes_args = PARAMETERIZED_INSTANCES.with(|inst_ref| {
                        inst_ref
                            .borrow()
                            .get(instance_name)
                            .is_some_and(|instance| instance.params.len() == instance_args.len())
                    });
                    if takes_args {
                        let vars = super::global_state::state_vars_in_scope();
                        let inst_args =
                            super::instance_arguments(instance_args, env, defs, vars.as_deref());
                        let instance_defs = super::global_state::parameterized_definitions(
                            instance_name,
                            inst_args,
                        )
                        .unwrap_or_default();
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
                                InstanceCall { params, args, body },
                                env,
                                (defs, &merged_defs),
                                target,
                                expanding,
                                reached,
                            )?;
                        }
                    }
                }
                _ => {}
            }
        }

        _ => {}
    }
    Ok(())
}
