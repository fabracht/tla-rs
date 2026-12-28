use std::borrow::Cow;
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
use super::error::Result;
#[cfg(feature = "profiling")]
use super::global_state::PROFILING_STATS;
use super::global_state::{
    forget_walked_in_order, remember_initial_infinite_sets, without_effects,
};
use super::helpers::{eval_bool, eval_elements};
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
    forget_walked_in_order();
    if !super::walk::walk_enabled() {
        remember_initial_infinite_sets(super::ast_utils::names_infinite_set(init, domains, defs));
    }
    if super::walk::walk_enabled() || observe.is_some() {
        return super::walk::walk_init(init, &mut initial_env, vars, defs, observe);
    }
    let mut results = Vec::new();
    let search = InitSearch {
        init,
        vars,
        domains,
        defs,
    };
    let (enumerated, seen) =
        without_effects(|| search.enumerate(&mut initial_env, vars, &mut results));
    if super::ast_utils::needs_walk_in_order(init, defs, seen)
        || !matches!(enumerated, Ok(Coverage::Complete))
    {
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

/// Whether what was gathered is known to hold everything it can.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Coverage {
    Complete,
    Partial,
}

impl Coverage {
    /// That of a conjunction or of a disjunction, by what is asked of its parts.
    fn when(is_complete: bool) -> Self {
        match is_complete {
            true => Coverage::Complete,
            false => Coverage::Partial,
        }
    }

    fn is_complete(self) -> bool {
        self == Coverage::Complete
    }
}

/// An initial predicate and what it is evaluated with.
struct InitSearch<'a> {
    init: &'a Expr,
    vars: &'a [Arc<str>],
    domains: &'a Env,
    defs: &'a Definitions,
}

impl InitSearch<'_> {
    /// Adds the states of `Init` that agree with the variables assigned in `env` to
    /// `results`, giving each of `unassigned` a value. They are not all found where `Init`
    /// has a disjunct that leaves the values of each variable open until another one has a
    /// value. An error can be one of a disjunct that TLC does not reach, so whether `Init`
    /// has it is left to the walker.
    fn enumerate(
        &self,
        env: &mut Env,
        unassigned: &[Arc<str>],
        results: &mut Vec<State>,
    ) -> Result<Coverage> {
        if unassigned.is_empty() {
            if with_on_mismatch(OnMismatch::False, || eval_bool(self.init, env, self.defs))? {
                let values: Vec<Value> = self
                    .vars
                    .iter()
                    .filter_map(|var| env.get(var).cloned())
                    .collect();
                results.push(super::infinite_sets::state_of(self.vars, values)?);
            }
            return Ok(Coverage::Complete);
        }
        let Some((position, candidates)) = self.next_assignment(env, unassigned) else {
            return Ok(Coverage::Partial);
        };
        let var = &unassigned[position];
        let others: Cow<'_, [Arc<str>]> = match position {
            0 => Cow::Borrowed(&unassigned[1..]),
            _ => unassigned
                .iter()
                .filter(|other| *other != var)
                .cloned()
                .collect(),
        };
        let mut coverage = Coverage::Complete;
        for candidate in candidates {
            env.insert(var.clone(), candidate);
            coverage = self.enumerate(env, &others, results)?;
            if !coverage.is_complete() {
                break;
            }
        }
        env.remove(var);
        Ok(coverage)
    }

    /// The first of `unassigned`, by its position, whose values are all known with the
    /// variables assigned so far, and these values. A variable that is compared with one
    /// without a value yet has to wait for it. The conditions of `Init` are evaluated only
    /// where they decide this: a disjunct that is FALSE gives no value and leaves none out.
    fn next_assignment(
        &self,
        env: &mut Env,
        unassigned: &[Arc<str>],
    ) -> Option<(usize, Vec<Value>)> {
        if let Some(Value::Set(domain)) = self.domains.get(&unassigned[0]) {
            return Some((0, domain.iter().cloned().collect()));
        }
        for evaluates_conditions in [false, true] {
            for (position, var) in unassigned.iter().enumerate() {
                let mut collector = Collector {
                    var,
                    vars: self.vars,
                    unassigned,
                    candidates: BTreeSet::new(),
                    evaluates_conditions,
                    fails: false,
                    given: 0,
                    expanding: Vec::new(),
                    calls: 0,
                };
                let coverage = collector.collect(self.init, env, self.defs, true);
                if collector.fails {
                    return None;
                }
                if coverage.is_complete() {
                    return Some((position, collector.candidates.into_iter().collect()));
                }
            }
        }
        None
    }
}

/// How deeply one recursive operator that can assign the variable is followed,
/// and how many calls of such operators are followed in all, while collecting
/// the variable's candidates. Past either, the candidates count as incomplete.
const MAX_INIT_RECURSION_DEPTH: usize = 4096;
const MAX_INIT_RECURSIVE_CALLS: usize = 100_000;
/// How deeply one recursive operator is followed with its arguments substituted,
/// which can grow at each call.
const MAX_INIT_SUBSTITUTED_DEPTH: usize = 256;

/// The values `var` is compared with or drawn from in an `Init`, gathered with
/// the variables before it assigned.
///
/// A subexpression is *reached* when TLC evaluates it while generating the
/// initial states with the variables assigned so far: every conjunct before it
/// on its path holds, or may hold, and every `IF`/`CASE` guard above it selects its branch.
/// An evaluation error in a reached expression that reads no unassigned
/// variable can be the spec's own, which `fails` tells; anywhere else an error
/// only means the expression does not give a candidate. A conjunct is taken to
/// hold for the one after it, and evaluated only when that one has an error, to
/// tell whether it is reached.
struct Collector<'v> {
    var: &'v Arc<str>,
    vars: &'v [Arc<str>],
    unassigned: &'v [Arc<str>],
    candidates: BTreeSet<Value>,
    /// Whether a condition that decides nothing else is evaluated to learn if it is FALSE.
    evaluates_conditions: bool,
    /// Whether an expression that is reached has an error.
    fails: bool,
    /// How many of the conjunctions around the expression have another conjunct that gives
    /// `var` a value: a subset relation is then only a condition, and its subsets are not
    /// listed.
    given: usize,
    expanding: Vec<Arc<str>>,
    calls: usize,
}

/// An operator body entered with its parameters bound to the evaluated
/// arguments, or, when one of them does not evaluate, with that argument and the
/// values of the others substituted, so a parameter never reads a binding of the caller.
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
    let values: Vec<Option<Value>> = args.iter().map(|arg| eval(arg, env, defs).ok()).collect();
    if values.iter().all(Option::is_some) {
        let bound = params
            .iter()
            .zip(values)
            .filter_map(|(param, value)| Some((param.clone(), env.insert(param.clone(), value?))));
        return CallBody::Bound(bound.collect());
    }
    let bindings: Vec<(Arc<str>, Expr)> = params
        .iter()
        .zip(args)
        .zip(values)
        .map(|((param, arg), value)| (param.clone(), value.map_or_else(|| arg.clone(), Expr::Lit)))
        .collect();
    CallBody::Substituted(crate::substitution::applied(body, &bindings))
}

impl Collector<'_> {
    /// Gathers the values `expr` gives the variable, and whether these are all the values it
    /// has where `expr` holds.
    fn collect(
        &mut self,
        expr: &Expr,
        env: &mut Env,
        defs: &Definitions,
        reached: bool,
    ) -> Coverage {
        let coverage = stacker::maybe_grow(super::STACK_RED_ZONE, super::STACK_GROWTH, || {
            self.collect_node(expr, env, defs, reached)
        });
        match self.evaluates_conditions && !coverage.is_complete() {
            true => Coverage::when(self.is_false(expr, env, defs, reached)),
            false => coverage,
        }
    }

    /// Whether `condition` is known to be FALSE. Its error counts when it is reached.
    fn is_false(
        &mut self,
        condition: &Expr,
        env: &mut Env,
        defs: &Definitions,
        reached: bool,
    ) -> bool {
        if !self.settled(condition, defs)
            || super::ast_utils::evaluation_is_observable(condition, defs)
        {
            return false;
        }
        match eval_bool(condition, env, defs) {
            Ok(holds) => !holds,
            Err(_) => {
                self.fails |= reached;
                false
            }
        }
    }

    /// [`Self::collect`] with `name` bound to `value`.
    fn collect_with_value(
        &mut self,
        (name, value): (&Arc<str>, Value),
        body: &Expr,
        env: &mut Env,
        defs: &Definitions,
        reached: bool,
    ) -> Coverage {
        let outer = env.insert(name.clone(), value);
        let coverage = self.collect(body, env, defs, reached);
        restore_env(env, vec![(name.clone(), outer)]);
        coverage
    }

    /// Whether `expr` reads none of the variables not yet assigned, so that its
    /// value, or its error, does not depend on them. `Trace` reads them all, but
    /// fails while one is unassigned as it does in TLC, so it does not count, nor
    /// do the other built-ins whose value depends on the run.
    fn settled(&self, expr: &Expr, defs: &Definitions) -> bool {
        !super::ast_utils::reads_variables(expr, self.unassigned, defs)
    }

    /// The value `var` takes from `var = value_side`: an error counts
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
            Err(_) => {
                self.fails |= reached && self.settled(value_side, defs);
                None
            }
        }
    }

    /// Evaluates the guard of an `IF` or `CASE` branch, once, as without the
    /// check. When the guard is reached and reads no unassigned variable, its
    /// truth decides whether its branches are reached and its error
    /// counts; otherwise its truth is `None`.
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
            Err(_) => {
                self.fails = true;
                None
            }
        };
        (holds, truth)
    }

    /// Whether TLC may go past the conjunct `guard`, or stop at its error: it is not FALSE,
    /// or not known to be, because it reads an unassigned variable or evaluating it once
    /// more could be observed. The walker then judges the error behind it.
    fn passes_conjunct(&self, guard: &Expr, env: &mut Env, defs: &Definitions) -> bool {
        !self.settled(guard, defs)
            || super::ast_utils::evaluation_is_observable(guard, defs)
            || !matches!(eval_bool(guard, env, defs), Ok(false))
    }

    fn is_variable(&self, expr: &Expr) -> bool {
        matches!(expr, Expr::Var(name) if name == self.var)
    }

    /// Whether a conjunct of `expr` is `x = e` or `x \in S` for the variable.
    fn is_given_by(&self, expr: &Expr) -> bool {
        match expr {
            Expr::And(l, r) => self.is_given_by(l) || self.is_given_by(r),
            Expr::LabeledAction(_, labeled) => self.is_given_by(labeled),
            Expr::Eq(l, r) => self.is_variable(l) || self.is_variable(r),
            Expr::In(elem, _) => self.is_variable(elem),
            _ => false,
        }
    }

    /// The candidates of `side` of a conjunction, whose other side is `other`.
    fn collect_side(
        &mut self,
        side: &Expr,
        other: &Expr,
        env: &mut Env,
        defs: &Definitions,
        reached: bool,
    ) -> Coverage {
        let given = usize::from(self.is_given_by(other));
        self.given += given;
        let coverage = self.collect(side, env, defs, reached);
        self.given -= given;
        coverage
    }

    fn collect_node(
        &mut self,
        expr: &Expr,
        env: &mut Env,
        defs: &Definitions,
        reached: bool,
    ) -> Coverage {
        match expr {
            Expr::Eq(l, r) => {
                let mut coverage = Coverage::Partial;
                for (assigned, value_side) in [(l, r), (r, l)] {
                    if self.is_variable(assigned)
                        && let Some(value) = self.assigned_value(value_side, env, defs, reached)
                    {
                        self.candidates.insert(value);
                        coverage = Coverage::Complete;
                    }
                }
                coverage
            }
            Expr::In(elem, set) if self.is_variable(elem) => {
                let Ok(elements) = eval_elements(set, env, defs) else {
                    return Coverage::Partial;
                };
                self.candidates.extend(elements);
                Coverage::Complete
            }
            Expr::Subset(part, whole) if self.is_variable(part) && self.given == 0 => {
                let subsets = Box::new(Expr::Powerset(whole.clone()));
                self.collect(&Expr::In(part.clone(), subsets), env, defs, reached)
            }
            Expr::And(l, r) => {
                let left = self.collect_side(l, r, env, defs, reached);
                let already_fails = std::mem::take(&mut self.fails);
                let right = self.collect_side(r, l, env, defs, reached);
                self.fails = already_fails || (self.fails && self.passes_conjunct(l, env, defs));
                Coverage::when(left.is_complete() || right.is_complete())
            }
            Expr::Or(l, r) => {
                let left = self.collect(l, env, defs, reached);
                let right = self.collect(r, env, defs, reached);
                Coverage::when(left.is_complete() && right.is_complete())
            }
            Expr::LabeledAction(_, labeled) => self.collect(labeled, env, defs, reached),
            Expr::QualifiedCall(instance, op, args) => {
                self.collect_instance_call(instance, op, args, env, defs, reached)
            }
            Expr::Exists(bound, domain, body) => {
                if !may_assign(body, self.var, &[], &[], defs, &mut Vec::new()) {
                    return Coverage::Partial;
                }
                let Ok(domain) = eval_elements(domain, env, defs) else {
                    return Coverage::Partial;
                };
                let mut are_complete = true;
                for value in domain {
                    let coverage =
                        self.collect_with_value((bound, value), body, env, defs, reached);
                    are_complete &= coverage.is_complete();
                }
                Coverage::when(are_complete)
            }
            Expr::If(condition, then_branch, else_branch) => {
                let (condition, truth) = self.guard(condition, env, defs, reached);
                let mut are_complete = true;
                for (taken_when, branch) in [(true, then_branch), (false, else_branch)] {
                    if !matches!(condition, Ok(holds) if holds != taken_when) {
                        let is_taken = truth == Some(taken_when);
                        let coverage = self.collect(branch, env, defs, is_taken);
                        are_complete &= coverage.is_complete();
                    }
                }
                Coverage::when(are_complete)
            }
            Expr::Case(branches) => {
                let mut undecided = reached;
                let mut are_complete = true;
                let mut may_have_branch = false;
                for (guard, result) in branches {
                    let (holds, truth) = self.guard(guard, env, defs, undecided);
                    undecided = truth == Some(false);
                    if !matches!(holds, Ok(false)) {
                        may_have_branch = true;
                        let coverage = self.collect(result, env, defs, truth == Some(true));
                        are_complete &= coverage.is_complete();
                    }
                }
                Coverage::when(may_have_branch && are_complete)
            }
            Expr::Let(bound, binding, body) => {
                self.collect_let((bound, binding, body), env, defs, reached)
            }
            Expr::Var(name) => {
                if let Some((params, body)) = defs.get(name)
                    && params.is_empty()
                    && !self.expanding.contains(name)
                {
                    self.expanding.push(name.clone());
                    let coverage = self.collect(body, env, defs, reached);
                    self.expanding.pop();
                    return coverage;
                }
                Coverage::Partial
            }
            Expr::CustomOp(name, left, right) => {
                self.collect(&infix_call(name, left, right), env, defs, reached)
            }
            Expr::FnCall(name, args)
                if let Some((params, body)) = defs.get(name)
                    && params.len() == args.len()
                    && may_assign(expr, self.var, &[], &[], defs, &mut Vec::new()) =>
            {
                self.collect_call(name, (params, body), args, env, defs, reached)
            }
            _ => Coverage::Partial,
        }
    }

    fn collect_let(
        &mut self,
        (bound, binding, body): (&Arc<str>, &Expr, &Expr),
        env: &mut Env,
        defs: &Definitions,
        reached: bool,
    ) -> Coverage {
        if let Some((params, op_body)) = super::ast_utils::let_definition(binding) {
            let mut local_defs = defs.clone();
            local_defs.insert(bound.clone(), (params, Arc::new(op_body.clone())));
            return self.collect(body, env, &local_defs, reached);
        }
        if let Some(operator) =
            super::ast_utils::operator_read_by_instance(bound, binding, body, env, defs)
        {
            return self.collect_let((bound, &operator, body), env, defs, reached);
        }
        match eval(binding, env, defs) {
            Ok(value) => self.collect_with_value((bound, value), body, env, defs, reached),
            Err(_) => {
                super::core::let_substituted(bound, binding, body, env, defs, |body, env, defs| {
                    self.collect(body, env, defs, reached)
                })
            }
        }
    }

    fn collect_instance_call(
        &mut self,
        instance: &Expr,
        op: &Arc<str>,
        args: &[Expr],
        env: &mut Env,
        defs: &Definitions,
        reached: bool,
    ) -> Coverage {
        let operator_in = |alias: &Arc<str>, key: &Arc<str>, definitions: &Definitions| {
            let (params, body) = definitions.get(key)?;
            (params.len() == args.len()).then(|| {
                let merged = super::with_instance_definitions(defs, alias, definitions);
                (params.clone(), body.clone(), merged)
            })
        };
        let operator = match instance {
            Expr::Var(alias) => super::global_state::RESOLVED_INSTANCES.with(|instances| {
                let instances = instances.borrow();
                operator_in(alias, op, instances.get(alias)?)
            }),
            Expr::FnCall(alias, instance_args) => {
                let given = super::instance_arguments(instance_args, env, defs, Some(self.vars));
                super::global_state::parameterized_definitions(alias, given).and_then(
                    |definitions| {
                        operator_in(alias, &crate::ast::instance_key(alias, op), &definitions)
                    },
                )
            }
            _ => None,
        };
        let Some((params, body, merged_defs)) = operator else {
            return Coverage::Partial;
        };
        match enter_call(&params, args, &body, env, defs) {
            CallBody::Bound(saved) => {
                let coverage = self.collect(&body, env, &merged_defs, reached);
                restore_env(env, saved);
                coverage
            }
            CallBody::Substituted(applied) => self.collect(&applied, env, &merged_defs, reached),
        }
    }

    fn collect_call(
        &mut self,
        name: &Arc<str>,
        (params, body): (&[Arc<str>], &Expr),
        args: &[Expr],
        env: &mut Env,
        defs: &Definitions,
        reached: bool,
    ) -> Coverage {
        let is_recursive = super::ast_utils::calls_itself(name, body, defs);
        let depth = self.expanding.iter().filter(|open| *open == name).count();
        let entered = enter_call(params, args, body, env, defs);
        let max_depth = match entered {
            CallBody::Bound(_) => MAX_INIT_RECURSION_DEPTH,
            CallBody::Substituted(_) => MAX_INIT_SUBSTITUTED_DEPTH,
        };
        let is_followed = !is_recursive
            || (depth < max_depth
                && self.calls < MAX_INIT_RECURSIVE_CALLS
                && !(matches!(entered, CallBody::Substituted(_))
                    && grows_when_substituted(args, env, defs)));
        self.calls += usize::from(is_recursive);
        self.expanding.push(name.clone());
        let coverage = match &entered {
            _ if !is_followed => Coverage::Partial,
            CallBody::Bound(_) => self.collect(body, env, defs, reached),
            CallBody::Substituted(applied) => self.collect(applied, env, defs, reached),
        };
        self.expanding.pop();
        if let CallBody::Bound(saved) = entered {
            restore_env(env, saved);
        }
        coverage
    }
}

/// Whether substituting the arguments of a recursive call can make them grow
/// at each call: an argument that does not evaluate yet and is neither a name nor an operator.
fn grows_when_substituted(args: &[Expr], env: &mut Env, defs: &Definitions) -> bool {
    args.iter().any(|arg| {
        !matches!(arg, Expr::Var(_))
            && !super::ast_utils::is_operator_reference(arg, env, defs)
            && eval(arg, env, defs).is_err()
    })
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
        Expr::In(elem, _) | Expr::Subset(elem, _) => is_target(elem),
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
