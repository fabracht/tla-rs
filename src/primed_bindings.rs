//! `LET q == x IN Set(q, 1)` with `Set(a, b) == a' = b`: the step primes what `q` stands
//! for, which the value of `x` has lost. The parser replaces `q` where it sees the prime.
//! An infix operator, and an operator of a module the spec extends, are calls it cannot
//! see into, so their arguments are looked at here, where the definitions are known:
//! `q` becomes `x` in an argument that the operator primes, `LET q == x IN Set(x, 1)`,
//! and stays bound to the value everywhere else.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::Arc;

use crate::ast::{Expr, FairnessConstraint, Spec};
use crate::eval::{
    Definitions, called_operator, mentions, parameterized_let_op, primes_through_lets,
    reads_variables, visit_subexpressions,
};
use crate::substitution::{fresh_name, substitute_expr};

/// The most subexpressions the replacements of one name may add up to. A chain of names
/// that each use the one before twice would double at every one of them; past this the
/// name stays bound to its value.
const MAX_REPLACED_SIZE: usize = 2_000;

/// The operators in scope that prime a parameter, and which of their parameters.
#[derive(Clone, Default)]
struct Operators {
    definitions: Definitions,
    primed: BTreeMap<Arc<str>, Vec<bool>>,
}

impl Operators {
    /// Adds `name`, or takes it out of scope when it primes none of its parameters.
    fn define(&mut self, name: &Arc<str>, params: Vec<Arc<str>>, body: Arc<Expr>) {
        self.definitions.remove(name);
        self.primed.remove(name);
        let local = Lets::of(&body).operators;
        let primes: Vec<bool> = params
            .iter()
            .map(|param| self.primes_with(local.as_ref(), &body, param))
            .collect();
        if primes.contains(&true) {
            self.definitions.insert(name.clone(), (params, body));
            self.primed.insert(name.clone(), primes);
        }
    }

    fn primes_with(&self, local: Option<&Definitions>, body: &Expr, name: &Arc<str>) -> bool {
        let name = std::slice::from_ref(name);
        match local {
            None => primes_through_lets(body, name, &self.definitions),
            Some(local) => {
                let mut all = self.definitions.clone();
                all.extend(local.clone());
                primes_through_lets(body, name, &all)
            }
        }
    }

    fn primes_argument(&self, operator: &Arc<str>, index: usize) -> bool {
        self.primed
            .get(operator)
            .or_else(|| self.primed.get(&crate::ast::infix_key(operator)))
            .is_some_and(|primed| primed.get(index) == Some(&true))
    }

    /// The operators of `definitions` that prime a parameter, themselves or through others.
    fn of(definitions: &Definitions) -> Self {
        let mut operators = Self::default();
        let mut candidates: Vec<_> = definitions
            .iter()
            .filter(|(_, (params, _))| !params.is_empty())
            .collect();
        loop {
            for (name, (params, body)) in &candidates {
                operators.define(name, params.clone(), body.clone());
            }
            let (found, missing): (Vec<_>, Vec<_>) = candidates
                .into_iter()
                .partition(|(name, _)| operators.definitions.contains_key(*name));
            let found: BTreeSet<&str> = found.iter().map(|(name, _)| name.as_ref()).collect();
            candidates = missing
                .into_iter()
                .filter(|(_, (_, body))| calls_one_of(body, &found))
                .collect();
            if candidates.is_empty() {
                return operators;
            }
        }
    }
}

fn calls_one_of(body: &Expr, operators: &BTreeSet<&str>) -> bool {
    !operators.is_empty()
        && visit_subexpressions(body, &|e| match e {
            Expr::FnCall(name, _) => operators.contains(name.as_ref()),
            Expr::CustomOp(name, ..) => {
                operators.contains(name.as_ref())
                    || operators.contains(crate::ast::infix_key(name).as_ref())
            }
            _ => false,
        })
}

/// What a replacement in progress knows where it is in an expression.
#[derive(Clone)]
struct Scope {
    operators: Rc<Operators>,
    definitions: Rc<Definitions>,
    /// The variables, and the names in scope that can stand for an expression of one.
    varying: Vec<Arc<str>>,
    task: Task,
}

#[derive(Clone)]
enum Task {
    /// Look for the `LET` names to replace.
    Find,
    /// Put the second name for the first in the arguments that are primed.
    Mark(Arc<str>, Arc<str>),
    /// Substitute as anywhere else.
    Substitute,
}

thread_local! {
    static SCOPE: RefCell<Option<Scope>> = const { RefCell::new(None) };
}

/// Restores what [`SCOPE`] held when dropped.
struct RestoreScope(Option<Scope>);

impl Drop for RestoreScope {
    fn drop(&mut self) {
        let previous = self.0.take();
        SCOPE.with(|cell| *cell.borrow_mut() = previous);
    }
}

fn within<T>(scope: Scope, body: impl FnOnce() -> T) -> T {
    let _restore = RestoreScope(SCOPE.with(|cell| cell.replace(Some(scope))));
    body()
}

fn scope() -> Option<Scope> {
    SCOPE.with(|cell| cell.borrow().clone())
}

/// `body`, run on what `LET name == binding` is around.
pub(crate) fn inside_value<T>(name: &Arc<str>, binding: &Expr, body: impl FnOnce() -> T) -> T {
    match scope() {
        Some(mut scope) if matches!(scope.task, Task::Find) => {
            if reads_variables(binding, &scope.varying, &scope.definitions) {
                scope.varying.push(name.clone());
            }
            within(scope, body)
        }
        _ => body(),
    }
}

/// `body`, run on the body of an operator with `params`.
pub(crate) fn inside_parameters<T>(params: &[Arc<str>], body: impl FnOnce() -> T) -> T {
    match scope() {
        Some(mut scope) if matches!(scope.task, Task::Find) => {
            scope.varying.extend(params.iter().cloned());
            within(scope, body)
        }
        _ => body(),
    }
}

/// `body`, run on what the `LET` operator `name` is defined around.
pub(crate) fn inside_operator<T>(name: &Arc<str>, binding: &Expr, body: impl FnOnce() -> T) -> T {
    match (scope(), parameterized_let_op(binding)) {
        (Some(mut scope), Some((params, op_body))) if !matches!(scope.task, Task::Substitute) => {
            let mut operators = scope.operators.as_ref().clone();
            operators.define(name, params, Arc::new(op_body.clone()));
            scope.operators = Rc::new(operators);
            within(scope, body)
        }
        _ => body(),
    }
}

/// What to put for a name in the argument at `index` of `operator`, when that is
/// what is being done and the operator primes the argument.
pub(crate) fn primed_substitution(operator: &Arc<str>, index: usize) -> Option<(Arc<str>, Expr)> {
    SCOPE.with(|cell| match cell.borrow().as_ref() {
        Some(Scope {
            operators,
            task: Task::Mark(name, marker),
            ..
        }) if operators.primes_argument(operator, index) => {
            Some((name.clone(), Expr::Var(marker.clone())))
        }
        _ => None,
    })
}

/// The name and body of `LET name == binding IN body` with `binding` for `name` in the
/// arguments that are primed, when it can read a variable. The name is a new one where
/// `binding` reads an outer `name`, as in `LET a == <<a, a>> IN Set(a, 1)`.
pub(crate) fn with_primed_arguments(
    name: Arc<str>,
    binding: &Expr,
    body: Expr,
) -> (Arc<str>, Expr) {
    let Some(scope) = scope().filter(|scope| matches!(scope.task, Task::Find)) else {
        return (name, body);
    };
    let local = Lets::of(&body).operators;
    if !scope.operators.primes_with(local.as_ref(), &body, &name)
        || !reads_variables(binding, &scope.varying, &scope.definitions)
    {
        return (name, body);
    }
    let own = fresh_name(&name, |candidate| {
        mentions(&body, candidate) || mentions(binding, candidate)
    });
    let marker = fresh_name(&name, |candidate| {
        *candidate == own || mentions(&body, candidate)
    });
    let task = |task: Task| Scope {
        task,
        ..scope.clone()
    };
    let replace = |expr: &Expr, from: &Arc<str>, to: &Expr| {
        within(task(Task::Substitute), || {
            substitute_expr(expr, &[(from.clone(), to.clone())])
        })
    };
    let renamed = replace(&body, &name, &Expr::Var(own.clone()));
    let marked = within(task(Task::Mark(own.clone(), marker.clone())), || {
        substitute_expr(&renamed, &[])
    });
    let uses = count(&marked, |e| matches!(e, Expr::Var(used) if *used == marker));
    if uses == 0 || uses * count(binding, |_| true) > MAX_REPLACED_SIZE {
        return (name, body);
    }
    let replaced = replace(&marked, &marker, binding);
    if mentions(binding, &name) {
        return (own, replaced);
    }
    let body = replace(&replaced, &own, &Expr::Var(name.clone()));
    (name, body)
}

fn count(expr: &Expr, counted: impl Fn(&Expr) -> bool) -> usize {
    let found = Cell::new(0);
    visit_subexpressions(expr, &|e| {
        found.set(found.get() + usize::from(counted(e)));
        false
    });
    found.get()
}

/// Replaces the primed `LET` names in everything `spec` checks.
pub(crate) fn substitute_in_spec(spec: &mut Spec) {
    let scope = Scope {
        operators: Rc::new(Operators::of(&spec.definitions)),
        definitions: Rc::new(spec.definitions.clone()),
        varying: spec.vars.clone(),
        task: Task::Find,
    };
    let replace = |expr: &mut Expr| {
        if let Some(replaced) = substitute(expr, &[], &scope) {
            *expr = replaced;
        }
    };
    for (params, body) in spec.definitions.values_mut() {
        if let Some(replaced) = substitute(body, params, &scope) {
            *body = Arc::new(replaced);
        }
    }
    let fairness = spec.fairness.iter_mut().flat_map(|constraint| {
        let (FairnessConstraint::Weak(subscript, action)
        | FairnessConstraint::Strong(subscript, action)) = constraint;
        [subscript, action]
    });
    let quantified = spec.quantified_fairness.iter_mut().map(|(_, _, body)| body);
    let properties = spec
        .liveness_properties
        .iter_mut()
        .map(|property| &mut property.formula);
    spec.init
        .iter_mut()
        .chain(&mut spec.next)
        .chain(&mut spec.invariants)
        .chain(fairness)
        .chain(quantified)
        .chain(properties)
        .for_each(replace);
}

/// `expr`, the body of an operator with `params`, with its primed `LET` names replaced;
/// `None` when it has none.
fn substitute(expr: &Expr, params: &[Arc<str>], scope: &Scope) -> Option<Expr> {
    let lets = Lets::of(expr);
    if !lets.bind_values || (scope.operators.definitions.is_empty() && lets.operators.is_none()) {
        return None;
    }
    let local = lets.operators.as_ref();
    let has_primed = visit_subexpressions(expr, &|e| match e {
        Expr::Let(name, binding, body) => {
            is_value(binding) && scope.operators.primes_with(local, body, name)
        }
        _ => false,
    });
    has_primed.then(|| {
        let replaced = within(scope.clone(), || {
            inside_parameters(params, || substitute_expr(expr, &[]))
        });
        with_action_names(expr, replaced, &scope.definitions)
    })
}

/// `replaced`, which was `written`, with a label on each of its disjuncts that no longer
/// looks like the call of an operator that it was, so its steps keep the operator's name.
fn with_action_names(written: &Expr, replaced: Expr, definitions: &Definitions) -> Expr {
    match (written, replaced) {
        (Expr::Or(left, right), Expr::Or(new_left, new_right)) => Expr::Or(
            Box::new(with_action_names(left, *new_left, definitions)),
            Box::new(with_action_names(right, *new_right, definitions)),
        ),
        (Expr::Exists(_, _, body), Expr::Exists(var, domain, new_body)) => Expr::Exists(
            var,
            domain,
            Box::new(with_action_names(body, *new_body, definitions)),
        ),
        (Expr::Let(..), replaced @ Expr::Let(..)) if *written != replaced => {
            match called_operator(written, definitions) {
                Some(name) => Expr::LabeledAction(name, Box::new(replaced)),
                None => replaced,
            }
        }
        (_, replaced) => replaced,
    }
}

/// What the `LET`s of an expression bind.
struct Lets {
    /// The operators with parameters, if any. Of those with one name, one that primes a
    /// parameter is taken.
    operators: Option<Definitions>,
    bind_values: bool,
}

impl Lets {
    fn of(expr: &Expr) -> Self {
        let operators = RefCell::new(Definitions::new());
        let bind_values = Cell::new(false);
        visit_subexpressions(expr, &|e| {
            if let Expr::Let(name, binding, _) = e {
                match parameterized_let_op(binding) {
                    Some((params, body)) if !params.is_empty() => {
                        let mut operators = operators.borrow_mut();
                        let is_primed = operators.get(name).is_some_and(|(params, body)| {
                            primes_through_lets(body, params, &operators)
                        });
                        if !is_primed {
                            operators.insert(name.clone(), (params, Arc::new(body.clone())));
                        }
                    }
                    Some(_) => {}
                    None => bind_values.set(bind_values.get() || is_value(binding)),
                }
            }
            false
        });
        Self {
            operators: Some(operators.into_inner()).filter(|operators| !operators.is_empty()),
            bind_values: bind_values.get(),
        }
    }
}

fn is_value(binding: &Expr) -> bool {
    !matches!(binding, Expr::FnDef(..) | Expr::Lambda(..))
        && parameterized_let_op(binding).is_none()
}
