//! What an expression reads or changes of the search itself (`TLCGet`, `TLCSet`), and the
//! constants the cfg replaces by a definition that does, which are evaluated at each use.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use super::Definitions;
use super::ast_utils::{
    Definition, definition, for_each_part, let_definition, names_let_instance, names_of,
};
use super::error::{EvalError, Result};
use super::global_state::{RESOLVED_INSTANCES, parameterized_definitions};
use crate::ast::{Expr, TlcExtOperator, Value};

/// How deeply the evaluations of replaced constants can be nested in one another when one of
/// them uses itself. That can end, when a register it sets decides so, and TLC's stack holds
/// a few hundred of them.
const MAX_NESTED_REPLACEMENTS: usize = 1000;

/// The replaced constants being evaluated.
struct Nesting {
    /// Each of them, with how many of its evaluations are nested in one another.
    active: Vec<(Arc<str>, usize)>,
    depth: usize,
    /// Whether [`MAX_NESTED_REPLACEMENTS`] was reached since the outermost of them began.
    /// None is then started inside itself any more: with two at each level they would never
    /// end.
    is_endless: bool,
}

thread_local! {
    static NESTING: RefCell<Nesting> = const {
        RefCell::new(Nesting { active: Vec::new(), depth: 0, is_endless: false })
    };
}

impl Nesting {
    fn enter(&mut self, name: &Arc<str>) {
        self.depth += 1;
        match self.active.iter_mut().find(|(active, _)| active == name) {
            Some((_, nested)) => *nested += 1,
            None => self.active.push((name.clone(), 1)),
        }
    }

    fn leave(&mut self, name: &Arc<str>) {
        self.depth -= 1;
        self.is_endless &= self.depth > 0;
        self.active.retain_mut(|(active, nested)| {
            *nested -= usize::from(active == name);
            *nested > 0
        });
    }

    fn holds(&self, name: &Arc<str>) -> bool {
        self.active.iter().any(|(active, _)| active == name)
    }
}

/// Ends the evaluation of the replaced constant it names, also when that fails or panics.
struct LeaveReplacement<'a>(&'a Arc<str>);

impl Drop for LeaveReplacement<'_> {
    fn drop(&mut self) {
        NESTING.with_borrow_mut(|nesting| nesting.leave(self.0));
    }
}

/// Begins the evaluation of the replaced constant `name`, unless it is nested in itself
/// without end.
fn enter_replacement(name: &Arc<str>) -> Option<LeaveReplacement<'_>> {
    NESTING.with_borrow_mut(|nesting| {
        nesting.is_endless |= nesting.depth >= MAX_NESTED_REPLACEMENTS;
        if nesting.is_endless && nesting.holds(name) {
            return None;
        }
        nesting.enter(name);
        Some(LeaveReplacement(name))
    })
}

/// Resumes the evaluation of the replaced constant it names, as it was.
struct ResumeReplacement<'a> {
    name: &'a Arc<str>,
    is_endless: bool,
}

impl Drop for ResumeReplacement<'_> {
    fn drop(&mut self) {
        NESTING.with_borrow_mut(|nesting| {
            nesting.enter(self.name);
            nesting.is_endless |= self.is_endless;
        });
    }
}

/// `evaluate` for what comes after a use of the replaced constant `name` in a conjunction
/// whose walk is still inside the definition of `name`.
pub(super) fn after_replacement<T>(name: &Arc<str>, evaluate: impl FnOnce() -> T) -> T {
    let resume = NESTING.with_borrow_mut(|nesting| {
        let is_endless = nesting.is_endless;
        nesting.leave(name);
        ResumeReplacement { name, is_endless }
    });
    let result = evaluate();
    drop(resume);
    result
}

/// `evaluate` for a use of the constant `name`, which the cfg replaces by `definition`. It is
/// an error once the constant is nested in itself without end.
pub(super) fn within_replacement<T>(
    name: &Arc<str>,
    definition: &Expr,
    evaluate: impl FnOnce() -> Result<T>,
) -> Result<T> {
    let Some(entered) = enter_replacement(name) else {
        let name = crate::ast::written_name(name);
        let definition = super::format_expr_brief(definition);
        return Err(EvalError::domain_error(format!(
            "constant '{name}' is replaced by '{definition}', which uses '{name}' itself, and its evaluation does not end"
        )));
    };
    let value = evaluate();
    drop(entered);
    value
}

/// Whether `expr` is evaluated anew at each use in the search, as TLC does, also when a
/// constant is replaced by it: it [`uses_search_data`]. `replacements` are the constants and
/// constant operators the cfg replaces that `defs` lacks. One that only takes a
/// `RandomElement` keeps the value it has before the search, where TLC takes another at each
/// use, because in TLA+ a constant has a single value.
pub(crate) fn varies_in_search(
    expr: &Expr,
    defs: &Definitions,
    replacements: &[(Arc<str>, Arc<str>)],
) -> bool {
    reaches(expr, defs, replacements, &is_search_data)
}

/// Whether the value of `expr` depends on `TLCGet("level")`, other than through a constant that
/// the cfg replaces, which has one value on both sides of a step.
pub(super) fn reads_level(expr: &Expr, defs: &Definitions) -> bool {
    let is_level = |part: &Expr| match part {
        Expr::TLCGet(key) => match key.as_ref() {
            Expr::Lit(Value::Str(key)) => key.as_ref() == "level",
            Expr::Lit(_) => false,
            _ => true,
        },
        _ => false,
    };
    finds_outside(expr, defs, &[], &is_level, &|part| {
        matches!(part, Expr::ReplacedConstant(..))
    })
}

/// Whether the value of `expr` depends on `Trace`, as [`reads_level`] on the level.
pub(super) fn reads_trace(expr: &Expr, defs: &Definitions) -> bool {
    let is_trace = |part: &Expr| matches!(part, Expr::TLCExt(TlcExtOperator::Trace, _));
    finds_outside(expr, defs, &[], &is_trace, &|part| {
        matches!(part, Expr::ReplacedConstant(..))
    })
}

/// Whether `expr` can have different values, or an effect each time, for the copies of a
/// state that one step generates. The level, the configuration and the `Trace` are the same
/// for all of them, while a register, any other statistic, a random element and the time can
/// change from one copy to the next.
pub(crate) fn varies_within_step(expr: &Expr, defs: &Definitions) -> bool {
    reaches(expr, defs, &[], &varies_itself_within_step)
}

/// Whether `part` varies within a step by what it itself is ([`varies_within_step`]).
pub(crate) fn varies_itself_within_step(part: &Expr) -> bool {
    match part {
        Expr::TLCGet(key) => !matches!(
            key.as_ref(),
            Expr::Lit(Value::Str(key)) if matches!(key.as_ref(), "level" | "config")
        ),
        Expr::TLCSet(..)
        | Expr::Print(..)
        | Expr::PrintT(_)
        | Expr::TLCExt(TlcExtOperator::GetOrDefault, _)
        | Expr::RandomElement(_)
        | Expr::JavaTime
        | Expr::SystemTime => true,
        _ => false,
    }
}

/// Whether `expr` reads or writes what the search leaves behind: the statistics of
/// `TLCGet` and the `TLCSet` registers.
pub(crate) fn uses_search_data(expr: &Expr, defs: &Definitions) -> bool {
    reaches(expr, defs, &[], &is_search_data)
}

/// [`uses_search_data`] without `TLCSet`, whose value is a constant.
pub(crate) fn reads_search_data(expr: &Expr, defs: &Definitions) -> bool {
    reaches(expr, defs, &[], &reads_search_itself)
}

/// Whether `expr` uses a built-in whose value depends on the run rather than on the
/// state (`TLCGet`, `RandomElement`, the time, `TLCExt`'s `Trace` and
/// `TLCGetOrDefault`).
pub(crate) fn uses_run_dependent_builtin(expr: &Expr, defs: &Definitions) -> bool {
    reaches(expr, defs, &[], &|part| {
        reads_search_itself(part)
            || matches!(
                part,
                Expr::RandomElement(_) | Expr::JavaTime | Expr::SystemTime
            )
    })
}

/// The registers of `TLCSet` that some expressions read.
pub(crate) enum ReadRegisters {
    /// Any of them: an expression computes which one it reads.
    Any,
    Named(BTreeSet<Value>),
}

impl ReadRegisters {
    /// Those that `exprs` read.
    pub(crate) fn of<'a>(exprs: impl IntoIterator<Item = &'a Expr>, defs: &Definitions) -> Self {
        let named = RefCell::new(BTreeSet::new());
        let is_computed = |part: &Expr| {
            let key = match part {
                Expr::TLCGet(key) => key.as_ref(),
                Expr::TLCExt(TlcExtOperator::GetOrDefault, args) => match args.first() {
                    Some(key) => key,
                    None => return false,
                },
                _ => return false,
            };
            match key {
                Expr::Lit(Value::Str(name)) if !name.starts_with("s:") => false,
                Expr::Lit(name) => {
                    named.borrow_mut().insert(name.clone());
                    false
                }
                _ => true,
            }
        };
        match exprs
            .into_iter()
            .any(|expr| reaches(expr, defs, &[], &is_computed))
        {
            true => Self::Any,
            false => Self::Named(named.into_inner()),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        matches!(self, Self::Named(names) if names.is_empty())
    }

    /// The registers of `all` that are read.
    pub(crate) fn among(&self, mut all: BTreeMap<Value, Value>) -> BTreeMap<Value, Value> {
        if let Self::Named(names) = self {
            all.retain(|name, _| names.contains(name));
        }
        all
    }
}

/// Whether `expr` makes a random choice, through what it uses as well, and its value depends on
/// nothing else that changes in a run: a variable of `vars`, an action, a register or the time.
pub(crate) fn is_random_constant(expr: &Expr, vars: &[Arc<str>], defs: &Definitions) -> bool {
    let chooses = |part: &Expr| matches!(part, Expr::RandomElement(_));
    reaches(expr, defs, &[], &chooses)
        && !reaches(expr, defs, &[], &|part| {
            is_changing(part) || matches!(part, Expr::Var(name) if vars.contains(name))
        })
}

/// Whether the value of `expr` can change in a run by what `expr` itself is, other than a name
/// or a random choice.
pub(crate) fn is_changing(expr: &Expr) -> bool {
    is_search_data(expr)
        || matches!(
            expr,
            Expr::JavaTime
                | Expr::SystemTime
                | Expr::Prime(_)
                | Expr::Unchanged(_)
                | Expr::EnabledOp(_)
                | Expr::InstanceEnabled(..)
                | Expr::BoxAction(..)
                | Expr::DiamondAction(..)
                | Expr::ActionCompose(..)
                | Expr::Always(_)
                | Expr::Eventually(_)
                | Expr::LeadsTo(..)
                | Expr::WeakFairness(..)
                | Expr::StrongFairness(..)
                | Expr::Unparsed(_)
        )
}

/// What an expression reads that can change in a step.
pub(crate) struct StateReads {
    pub(crate) variables: Vec<Arc<str>>,
    /// Whether it reads what [`reads_search_data`] looks for.
    pub(crate) search_data: bool,
    /// Whether a prime is written in it other than under an `ENABLED`, so that it may have no
    /// value in one state.
    pub(crate) next_state: bool,
}

/// What `expr`, through what it uses as well, reads of the state whose variables are `vars` and
/// of the search, or `None` if a step changes neither. A constant that the cfg replaces has one
/// value on both sides of a step, also when its definition reads the search.
pub(crate) fn state_reads(
    expr: &Expr,
    vars: &[Arc<str>],
    defs: &Definitions,
) -> Option<StateReads> {
    let is_replaced = |part: &Expr| matches!(part, Expr::ReplacedConstant(..));
    let is_primed = |part: &Expr| {
        matches!(
            part,
            Expr::Prime(_)
                | Expr::Unchanged(_)
                | Expr::BoxAction(..)
                | Expr::DiamondAction(..)
                | Expr::ActionCompose(..)
        )
    };
    let has_own_step = |part: &Expr| {
        is_replaced(part) || matches!(part, Expr::EnabledOp(_) | Expr::InstanceEnabled(..))
    };
    let used = uses_outside(expr, defs, &[], &|_| false, &is_replaced).1;
    let reads = StateReads {
        variables: vars
            .iter()
            .filter(|var| used.iter().any(|name| name.names(var)))
            .cloned()
            .collect(),
        search_data: finds_outside(expr, defs, &[], &reads_search_itself, &is_replaced),
        next_state: finds_outside(expr, defs, &[], &is_primed, &has_own_step),
    };
    (reads.search_data || !reads.variables.is_empty()).then_some(reads)
}

/// Those of the definitions `sought` that `expr` uses, also through others, but not those that only
/// one of them uses.
pub(crate) fn first_used(
    sought: &BTreeSet<Arc<str>>,
    expr: &Expr,
    defs: &Definitions,
) -> BTreeSet<Arc<str>> {
    let found = std::cell::RefCell::new(BTreeSet::new());
    let is_one = |part: &Expr| match part {
        Expr::Var(name) | Expr::FnCall(name, _) | Expr::CustomOp(name, ..)
            if sought.contains(name) =>
        {
            found.borrow_mut().insert(name.clone());
            true
        }
        _ => false,
    };
    uses_outside(expr, defs, &[], &|_| false, &is_one);
    found.into_inner()
}

/// Whether `expr` calls an operator of an instance.
pub(crate) fn calls_instance(
    expr: &Expr,
    defs: &Definitions,
    replacements: &[(Arc<str>, Arc<str>)],
) -> bool {
    reaches(expr, defs, replacements, &|part| {
        matches!(part, Expr::QualifiedCall(..))
    })
}

/// The names that `expr` uses and that neither it nor one of `params` binds, instances among them.
pub(crate) fn free_names(expr: &Expr, params: &[Arc<str>]) -> BTreeSet<Arc<str>> {
    free_uses(expr, params)
        .into_iter()
        .map(|used| used.instance.unwrap_or(used.name))
        .collect()
}

/// [`free_names`] with the operators that `expr` uses of instances.
pub(crate) fn free_uses(expr: &Expr, params: &[Arc<str>]) -> BTreeSet<Use> {
    let mut search = Search {
        is_sought: &|_| false,
        is_left_out: &|_| false,
        pending: Vec::new(),
        in_constant: false,
    };
    search.finds(expr, &mut params.to_vec());
    search.pending.into_iter().collect()
}

fn reads_search_itself(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::TLCGet(_) | Expr::TLCExt(TlcExtOperator::Trace | TlcExtOperator::GetOrDefault, _)
    )
}

fn is_search_data(part: &Expr) -> bool {
    reads_search_itself(part) || matches!(part, Expr::TLCSet(..))
}

/// Whether `is_sought` holds for a part of `expr` or of what `expr` uses, as the evaluator
/// finds it: a definition of `defs`, the target of one of `replacements`, an operator passed
/// by its name, and an operator of an instance of the run with the arguments and the `WITH`
/// expressions it uses. A name that a binder or a parameter gives is not a definition that is
/// spelled like it.
fn reaches(
    expr: &Expr,
    defs: &Definitions,
    replacements: &[(Arc<str>, Arc<str>)],
    is_sought: &dyn Fn(&Expr) -> bool,
) -> bool {
    finds_outside(expr, defs, replacements, is_sought, &|_| false)
}

/// [`reaches`] without looking into the parts that `is_left_out` holds for.
fn finds_outside(
    expr: &Expr,
    defs: &Definitions,
    replacements: &[(Arc<str>, Arc<str>)],
    is_sought: &dyn Fn(&Expr) -> bool,
    is_left_out: &dyn Fn(&Expr) -> bool,
) -> bool {
    uses_outside(expr, defs, replacements, is_sought, is_left_out).0
}

/// [`finds_outside`] with the names used by what it looked into, which is all if it found nothing.
fn uses_outside(
    expr: &Expr,
    defs: &Definitions,
    replacements: &[(Arc<str>, Arc<str>)],
    is_sought: &dyn Fn(&Expr) -> bool,
    is_left_out: &dyn Fn(&Expr) -> bool,
) -> (bool, BTreeSet<Use>) {
    let mut search = Search {
        is_sought,
        is_left_out,
        pending: Vec::new(),
        in_constant: false,
    };
    let mut seen: BTreeSet<Use> = BTreeSet::new();
    if search.finds(expr, &mut Vec::new()) {
        return (true, seen);
    }
    let mut instances = GivenInstances::default();
    while let Some(used) = search.pending.pop() {
        if !seen.insert(used.clone()) {
            continue;
        }
        let found = match &used.instance {
            Some(alias) => instances.operator(alias, &used.name),
            None => instances.definition_in_run(defs, &used.name),
        };
        if let Some((params, body)) = found {
            let mut bound: Vec<Arc<str>> = used.bound.into_iter().chain(params).collect();
            search.in_constant = used.in_constant;
            if search.finds(&body, &mut bound) {
                return (true, seen);
            }
        } else if used.instance.is_none() {
            let replacement = replacements.iter().find(|(name, _)| *name == used.name);
            let target = replacement.map(|(_, target)| Use::of_name(target, used.in_constant));
            search.pending.extend(target);
        }
    }
    (false, seen)
}

/// The definitions of the instances of the run that have parameters, each given arguments
/// that stand for nothing: an argument is looked into where the call is written.
#[derive(Default)]
pub(crate) struct GivenInstances(HashMap<Arc<str>, Definitions>);

impl GivenInstances {
    /// The operator `name` of the instance `alias` of the run.
    pub(crate) fn operator(&mut self, alias: &Arc<str>, name: &Arc<str>) -> Option<Definition> {
        let resolved =
            RESOLVED_INSTANCES.with(|instances| instances.borrow().get(alias)?.get(name).cloned());
        resolved.or_else(|| self.keyed(alias, &crate::ast::instance_key(alias, name)))
    }

    /// The definition `name` of `defs`, or of an instance of the run.
    pub(crate) fn definition_in_run(
        &mut self,
        defs: &Definitions,
        name: &Arc<str>,
    ) -> Option<Definition> {
        match definition(defs, name) {
            Some(found) => Some(found.into_owned()),
            None => self.definition(name),
        }
    }

    /// The definition that others of its instance name by its [key](crate::ast::instance_key).
    fn definition(&mut self, key: &Arc<str>) -> Option<Definition> {
        key.match_indices('.')
            .find_map(|(dot, _)| self.keyed(&key[..dot], key))
    }

    fn keyed(&mut self, alias: &str, key: &Arc<str>) -> Option<Definition> {
        if !self.0.contains_key(alias) {
            let params = super::global_state::parameterized_instance(alias)?
                .params
                .len();
            let arguments = vec![Expr::Var(crate::intern::intern("$argument")); params];
            let alias: Arc<str> = alias.into();
            let given = parameterized_definitions(&alias, arguments)?;
            self.0.insert(alias, given);
        }
        self.0.get(alias)?.get(key).cloned()
    }
}

/// A name an expression uses that nothing in the expression binds, or an operator of an
/// instance, with the bound names that the instance reads when a `LET` declares it.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Use {
    pub(crate) instance: Option<Arc<str>>,
    pub(crate) name: Arc<str>,
    pub(crate) bound: BTreeSet<Arc<str>>,
    /// Whether an [`Expr::RandomConstant`] uses it, whose choices do not change in the run.
    pub(crate) in_constant: bool,
}

impl Use {
    pub(crate) fn of_name(name: &Arc<str>, in_constant: bool) -> Self {
        Self {
            instance: None,
            name: name.clone(),
            bound: BTreeSet::new(),
            in_constant,
        }
    }

    /// The use as an expression, without the arguments of an operator.
    pub(crate) fn expr(&self) -> Expr {
        match &self.instance {
            Some(path) => {
                let instance = Box::new(Expr::Var(path.clone()));
                Expr::QualifiedCall(instance, self.name.clone(), Vec::new())
            }
            None => Expr::Var(self.name.clone()),
        }
    }

    /// Whether this is a use of the variable, constant or definition `name`.
    fn names(&self, name: &Arc<str>) -> bool {
        self.instance.is_none() && self.name == *name
    }
}

struct Search<'a> {
    is_sought: &'a dyn Fn(&Expr) -> bool,
    is_left_out: &'a dyn Fn(&Expr) -> bool,
    /// What the expressions looked at use.
    pending: Vec<Use>,
    /// [`Use::in_constant`] of the expression looked at.
    in_constant: bool,
}

impl Search<'_> {
    /// Whether `is_sought` holds for a part of `expr`, inside binders of the names in
    /// `bound`. If not, what `expr` uses is pending.
    fn finds(&mut self, expr: &Expr, bound: &mut Vec<Arc<str>>) -> bool {
        if (self.is_left_out)(expr) {
            return false;
        }
        let outside = bound.len();
        let is_fixed = self.in_constant && matches!(expr, Expr::RandomElement(_));
        let found = (!is_fixed && (self.is_sought)(expr)) || self.finds_inside(expr, bound);
        bound.truncate(outside);
        found
    }

    fn finds_inside(&mut self, expr: &Expr, bound: &mut Vec<Arc<str>>) -> bool {
        match expr {
            Expr::Forall(name, domain, body)
            | Expr::Exists(name, domain, body)
            | Expr::Choose(name, domain, body)
            | Expr::FnDef(name, domain, body)
            | Expr::SetFilter(name, domain, body)
            | Expr::SetMap(name, domain, body) => {
                self.finds(domain, bound) || self.finds_with(name, body, bound)
            }
            Expr::ChooseUnbounded(name, body) => self.finds_with(name, body, bound),
            Expr::Lambda(params, body) => {
                bound.extend(params.iter().cloned());
                self.finds(body, bound)
            }
            Expr::Let(name, binding, body) => {
                let outside = bound.len();
                let in_binding = if let Some((params, operator)) = let_definition(binding) {
                    bound.push(name.clone());
                    bound.extend(params);
                    self.finds(operator, bound)
                } else {
                    self.finds(binding, bound)
                };
                bound.truncate(outside);
                in_binding || self.finds_with(name, body, bound)
            }
            Expr::RandomConstant(_, _, body) => {
                let outside = std::mem::replace(&mut self.in_constant, true);
                let found = self.finds(body, bound);
                self.in_constant = outside;
                found
            }
            Expr::QualifiedCall(instance, operator, args) => {
                if let Expr::Var(alias) | Expr::FnCall(alias, _) = instance.as_ref() {
                    let reads_bound = names_let_instance(instance);
                    self.pending.push(Use {
                        instance: Some(alias.clone()),
                        name: operator.clone(),
                        bound: bound.iter().filter(|_| reads_bound).cloned().collect(),
                        in_constant: self.in_constant,
                    });
                }
                let given = match instance.as_ref() {
                    Expr::FnCall(_, given) => given.as_slice(),
                    _ => &[],
                };
                given
                    .iter()
                    .chain(args)
                    .any(|argument| self.finds(argument, bound))
            }
            _ => {
                let free = names_of(expr).iter().filter(|name| !bound.contains(name));
                let in_constant = self.in_constant;
                self.pending
                    .extend(free.map(|name| Use::of_name(name, in_constant)));
                let mut found = false;
                for_each_part(expr, &mut |part| found = found || self.finds(part, bound));
                found
            }
        }
    }

    fn finds_with(&mut self, name: &Arc<str>, body: &Expr, bound: &mut Vec<Arc<str>>) -> bool {
        bound.push(name.clone());
        self.finds(body, bound)
    }
}
