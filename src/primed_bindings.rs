//! `LET q == x IN Set(q, 1)` with `Set(a, b) == a' = b`: the step primes what `q` stands
//! for, which the value of `x` has lost. The parser replaces `q` where it sees the prime.
//! An infix operator, and an operator of a module the spec extends, are calls it cannot
//! see into, so their arguments are looked at here, where the definitions are known:
//! `q` becomes `x` in an argument that the operator primes, `LET q == x IN Set(x, 1)`,
//! and stays bound to the value everywhere else.
//!
//! An expression is read twice. [`Analysis`] finds the names whose uses are primed, and
//! nothing more happens where there is none. A substitution of nothing then copies the
//! expression with a [`Replacement`] in progress, which knows at every primed argument
//! what each of these names stands for.

use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use std::sync::Arc;

use crate::ast::{Expr, FairnessConstraint, Spec};
use crate::eval::{
    Definitions, STACK_GROWTH, STACK_RED_ZONE, called_operator, defines_temporal, for_each_part,
    mentions, names_of, parameterized_let_op, reads_variables,
};
use crate::substitution::{
    PRIMED, are_defined_together, is_forward, split_forward, substitute_expr,
};
use crate::symmetry::Fnv;

/// The most subexpressions an argument is written out to. A larger one is put inside the
/// `LET`s it needs: a chain of names that each use the one before twice would double at
/// every one of them.
const MAX_WRITTEN_SIZE: usize = 200;

/// The most uses of a parameter in an argument before it is given a `LET` there.
const MAX_REPEATED: usize = 8;

/// Which parameters of an operator it primes.
type Primes = Rc<[bool]>;

/// The names an expression binds in the last of its parts.
fn names_bound(expr: &Expr) -> &[Arc<str>] {
    match expr {
        Expr::Let(name, ..)
        | Expr::Forall(name, ..)
        | Expr::Exists(name, ..)
        | Expr::Choose(name, ..)
        | Expr::ChooseUnbounded(name, _)
        | Expr::FnDef(name, ..)
        | Expr::SetFilter(name, ..)
        | Expr::SetMap(name, ..) => std::slice::from_ref(name),
        Expr::Lambda(params, _) => params,
        _ => &[],
    }
}

/// Calls `visit` on `expr` and everything it is made of.
fn for_each_subexpression<'a>(expr: &'a Expr, visit: &mut dyn FnMut(&'a Expr)) {
    stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || {
        visit(expr);
        for_each_part(expr, &mut |part| for_each_subexpression(part, visit));
    });
}

/// Whether `expr` has a use of `name`, primed or not.
pub(crate) fn uses(expr: &Expr, name: &Arc<str>) -> bool {
    let mut is_used = false;
    for_each_subexpression(expr, &mut |part| is_used |= names_of(part).contains(name));
    is_used
}

/// A name in scope where [`Analysis`] is.
struct Named {
    name: Arc<str>,
    is_primed: bool,
    operator: Option<Primes>,
}

impl Named {
    fn value(name: &Arc<str>) -> Self {
        Self {
            name: name.clone(),
            is_primed: false,
            operator: None,
        }
    }
}

/// What [`Analysis`] finds in one expression, by the addresses of its parts.
#[derive(Default)]
struct Found {
    /// The bodies of the `LET`s whose name is primed inside.
    primed: HashSet<*const Expr>,
    /// What the `LET` operators and `LAMBDA`s bound to a name prime, by their bodies.
    operators: HashMap<*const Expr, Primes>,
    /// The same by name, for those used in their own definition or before it.
    recursive: BTreeMap<Arc<str>, Primes>,
}

/// The names that are primed in an expression, through the arguments of the operators
/// that prime them and through the `LET` names bound to an expression of them.
struct Analysis<'a> {
    operators: &'a BTreeMap<Arc<str>, Primes>,
    scope: Vec<Named>,
    found: Found,
    /// Whether a recursive operator was found to prime a parameter after it was used.
    is_outdated: bool,
}

impl<'a> Analysis<'a> {
    /// What is found in `body`, and which of `params` it primes.
    fn of(
        params: &[Arc<str>],
        body: &Expr,
        operators: &'a BTreeMap<Arc<str>, Primes>,
    ) -> (Primes, Found) {
        let mut analysis = Self {
            operators,
            scope: Vec::new(),
            found: Found::default(),
            is_outdated: false,
        };
        loop {
            let primes = analysis.inside(params, |inside| inside.visit(body));
            if !std::mem::take(&mut analysis.is_outdated) {
                return (primes, analysis.found);
            }
        }
    }

    /// `visit` run where `names` are bound, and which of them it found primed.
    fn inside(&mut self, names: &[Arc<str>], visit: impl FnOnce(&mut Self)) -> Primes {
        let outer = self.scope.len();
        self.scope.extend(names.iter().map(Named::value));
        visit(self);
        self.scope
            .drain(outer..)
            .map(|named| named.is_primed)
            .collect()
    }

    fn mark(&mut self, name: &Arc<str>) {
        if let Some(named) = self.scope.iter_mut().rfind(|named| named.name == *name) {
            named.is_primed = true;
        }
    }

    fn mark_names(&mut self, expr: &Expr) {
        for_each_subexpression(expr, &mut |part| {
            names_of(part).iter().for_each(|name| self.mark(name));
        });
    }

    fn primes_of(&self, operator: &Arc<str>) -> Option<Primes> {
        match self.scope.iter().rfind(|named| named.name == *operator) {
            Some(named) => named.operator.clone(),
            None => self
                .found
                .recursive
                .get(operator)
                .or_else(|| self.operators.get(operator))
                .cloned(),
        }
    }

    fn visit(&mut self, expr: &Expr) {
        stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || self.visit_node(expr));
    }

    fn visit_node(&mut self, expr: &Expr) {
        match expr {
            Expr::Prime(_) | Expr::Unchanged(_) => {
                names_of(expr).iter().for_each(|name| self.mark(name));
            }
            Expr::BoxAction(action, subscript) | Expr::DiamondAction(action, subscript) => {
                self.mark_names(subscript);
                self.visit(action);
                self.visit(subscript);
            }
            Expr::FnCall(operator, args) => {
                self.mark_primed_arguments(operator, args);
                args.iter().for_each(|arg| self.visit(arg));
            }
            Expr::CustomOp(operator, left, right) => {
                self.mark_primed_arguments(operator, [left.as_ref(), right.as_ref()]);
                self.visit(left);
                self.visit(right);
            }
            Expr::Let(name, operand, _) if name.as_ref() == PRIMED => {
                self.mark_names(operand);
                self.visit(operand);
            }
            Expr::Let(name, binding, body) => self.visit_let(name, binding, body),
            Expr::Forall(_, domain, body)
            | Expr::Exists(_, domain, body)
            | Expr::Choose(_, domain, body)
            | Expr::FnDef(_, domain, body)
            | Expr::SetFilter(_, domain, body)
            | Expr::SetMap(_, domain, body) => {
                self.visit(domain);
                self.inside(names_bound(expr), |inside| inside.visit(body));
            }
            Expr::ChooseUnbounded(_, body) | Expr::Lambda(_, body) => {
                self.inside(names_bound(expr), |inside| inside.visit(body));
            }
            Expr::InstanceEnabled(bindings, action) => {
                bindings.iter().for_each(|(_, value)| self.visit(value));
                let names: Vec<Arc<str>> = bindings.iter().map(|(name, _)| name.clone()).collect();
                self.inside(&names, |inside| inside.visit(action));
            }
            _ => for_each_part(expr, &mut |part| self.visit(part)),
        }
    }

    fn mark_primed_arguments<'e>(
        &mut self,
        operator: &Arc<str>,
        args: impl IntoIterator<Item = &'e Expr>,
    ) {
        let Some(primes) = self.primes_of(operator) else {
            return;
        };
        for (arg, _) in args
            .into_iter()
            .zip(&*primes)
            .filter(|(_, primed)| **primed)
        {
            self.mark_names(arg);
        }
    }

    fn visit_let(&mut self, name: &Arc<str>, binding: &Expr, body: &Expr) {
        let operator = match (parameterized_let_op(binding), binding) {
            (Some((params, op_body)), _) => Some((params, op_body)),
            (None, Expr::Lambda(params, op_body)) => Some((params.clone(), op_body.as_ref())),
            _ => None,
        };
        let primes = match (&operator, binding) {
            (Some((params, op_body)), _) => Some(self.visit_operator(name, params, op_body)),
            (None, Expr::Var(alias)) => self.primes_of(alias),
            (None, Expr::FnDef(..)) => {
                self.inside(std::slice::from_ref(name), |inside| inside.visit(binding));
                None
            }
            _ => {
                self.visit(binding);
                None
            }
        };
        self.scope.push(Named {
            operator: primes,
            ..Named::value(name)
        });
        self.visit(body);
        let is_primed = self.scope.pop().is_some_and(|named| named.is_primed)
            || self
                .scope
                .iter()
                .any(|named| named.is_primed && are_defined_together(&named.name, name));
        if is_primed {
            self.found.primed.insert(std::ptr::from_ref(body));
            match operator {
                Some((params, op_body)) => {
                    self.inside(&params, |inside| inside.mark_names(op_body));
                }
                None => self.mark_names(binding),
            }
        }
    }

    fn visit_operator(&mut self, name: &Arc<str>, params: &[Arc<str>], op_body: &Expr) -> Primes {
        let known = self.found.recursive.get(name).cloned();
        let is_recursive = known.is_some() || is_forward(name) || mentions(op_body, name);
        self.scope.push(Named {
            operator: known.clone(),
            ..Named::value(name)
        });
        let primes = self.inside(params, |inside| inside.visit(op_body));
        self.scope.pop();
        let primes: Primes = match &known {
            Some(known) if known.len() == primes.len() => {
                primes.iter().zip(&**known).map(|(a, b)| *a || *b).collect()
            }
            _ => primes,
        };
        if is_recursive && primes.contains(&true) && known.as_ref() != Some(&primes) {
            self.found.recursive.insert(name.clone(), primes.clone());
            self.is_outdated = true;
        }
        self.found
            .operators
            .insert(std::ptr::from_ref(op_body), primes.clone());
        primes
    }
}

/// What an expression has that matters here, found by reading it once.
#[derive(Default)]
struct Outline {
    binds_value: bool,
    binds_function: bool,
    binds_operator: bool,
    primes_bound_name: bool,
    /// The operators of the spec with parameters that it names.
    operators: BTreeSet<Arc<str>>,
    /// The largest number that [`numbered`] has put behind a name in it.
    last_number: u64,
}

impl Outline {
    fn of(expr: &Expr, vars: &[Arc<str>], definitions: &Definitions) -> Self {
        let mut outline = Self::default();
        let is_operator = |name: &Arc<str>| {
            definitions
                .get(name)
                .is_some_and(|(params, _)| !params.is_empty())
        };
        for_each_subexpression(expr, &mut |part| {
            for name in names_of(part).iter().chain(names_bound(part)) {
                let number = name.rsplit_once('$').and_then(|(_, n)| n.parse().ok());
                outline.last_number = outline.last_number.max(number.unwrap_or(0));
            }
            let named = match part {
                Expr::FnCall(name, _) | Expr::CustomOp(name, ..) => Some(name),
                Expr::Prime(name) => {
                    outline.primes_bound_name |= !vars.contains(name);
                    None
                }
                Expr::Unchanged(names) => {
                    outline.primes_bound_name |= names.iter().any(|name| !vars.contains(name));
                    None
                }
                Expr::Let(_, binding, _) => {
                    outline.binds_function |= matches!(**binding, Expr::FnDef(..));
                    match parameterized_let_op(binding) {
                        Some((params, _)) => outline.binds_operator |= !params.is_empty(),
                        None if matches!(**binding, Expr::Lambda(..)) => {
                            outline.binds_operator = true;
                        }
                        None => outline.binds_value = true,
                    }
                    match binding.as_ref() {
                        Expr::Var(alias) => Some(alias),
                        _ => None,
                    }
                }
                _ => None,
            };
            if let Some(name) = named.filter(|name| is_operator(name)) {
                outline.operators.insert(name.clone());
            }
        });
        outline
    }

    fn may_prime_a_value(&self) -> bool {
        self.binds_value
            && (self.binds_operator
                || !self.operators.is_empty()
                || (self.binds_function && self.primes_bound_name))
    }
}

/// Which parameters are primed by each operator of `definitions` that primes one and is
/// named by `used`, or by an operator so named.
fn priming_operators(
    used: BTreeSet<Arc<str>>,
    vars: &[Arc<str>],
    definitions: &Definitions,
) -> BTreeMap<Arc<str>, Primes> {
    let mut callers: BTreeMap<Arc<str>, Vec<Arc<str>>> = BTreeMap::new();
    let mut pending: Vec<Arc<str>> = used.iter().cloned().collect();
    let mut reached = used;
    while let Some(name) = pending.pop() {
        let Some((_, body)) = definitions.get(&name) else {
            continue;
        };
        for callee in Outline::of(body, vars, definitions).operators {
            if reached.insert(callee.clone()) {
                pending.push(callee.clone());
            }
            callers.entry(callee).or_default().push(name.clone());
        }
    }
    let mut priming: BTreeMap<Arc<str>, Primes> = BTreeMap::new();
    let mut outdated: VecDeque<Arc<str>> = reached.into_iter().collect();
    while let Some(name) = outdated.pop_front() {
        let Some((params, body)) = definitions.get(&name) else {
            continue;
        };
        let (primes, _) = Analysis::of(params, body, &priming);
        if primes.contains(&true) && priming.get(&name) != Some(&primes) {
            priming.insert(name.clone(), primes);
            outdated.extend(callers.get(&name).into_iter().flatten().cloned());
        }
    }
    priming
}

/// What a name whose uses are primed stands for.
struct Bound {
    binding: Expr,
    /// The places in the scope of the names in `binding` that stand for something too.
    refers_to: Vec<usize>,
    /// How many subexpressions it has with these names replaced as well.
    size: usize,
    /// `binding` with these names replaced, unless one of them or itself is an operator or
    /// a recursive function, which only a `LET` can define.
    written: OnceCell<Option<Rc<Expr>>>,
    carried: Carried,
}

/// How [`Replacement::inside_lets`] defines a name again around an argument.
struct Carried {
    /// The name it has there. No binder has it, so none between the definition and the
    /// argument can take what the argument or another of these definitions refers to.
    name: Arc<str>,
    /// Whether the definition uses the name it defines.
    is_recursive: bool,
    /// The operators of the same `LET` that the definition uses before they are defined.
    later: Vec<Arc<str>>,
    /// The definition, with the names it refers to as they are there.
    binding: OnceCell<Rc<Expr>>,
}

/// A name in scope where a [`Replacement`] is.
struct Item {
    /// The name in the expression that is copied, and in the copy.
    source: Arc<str>,
    name: Arc<str>,
    operator: Option<Primes>,
    bound: Option<Bound>,
}

/// A replacement in progress.
struct Replacement {
    operators: Rc<BTreeMap<Arc<str>, Primes>>,
    definitions: Rc<Definitions>,
    found: Found,
    /// The variables, and the names in scope that can stand for an expression of one.
    varying: Vec<Arc<str>>,
    /// How many of these are variables.
    variables: usize,
    scope: Vec<Item>,
    /// The names that what a name stands for refers to, which no binder inside may have.
    captured: Rc<BTreeSet<Arc<str>>>,
    last_number: u64,
    has_replaced: bool,
}

thread_local! {
    static REPLACEMENT: RefCell<Option<Box<Replacement>>> = const { RefCell::new(None) };
}

/// Puts back the replacement that was in progress when dropped.
struct RestoreReplacement(Option<Box<Replacement>>);

impl Drop for RestoreReplacement {
    fn drop(&mut self) {
        let outer = self.0.take();
        REPLACEMENT.with(|cell| *cell.borrow_mut() = outer);
    }
}

/// `body` run with no replacement in progress, so that it substitutes as anywhere else.
pub(crate) fn suspended<T>(body: impl FnOnce() -> T) -> T {
    let _restore = RestoreReplacement(REPLACEMENT.with(|cell| cell.borrow_mut().take()));
    body()
}

/// `body` run on the replacement in progress, if there is one.
fn with_replacement<T>(body: impl FnOnce(&mut Replacement) -> T) -> Option<T> {
    let mut restore = RestoreReplacement(REPLACEMENT.with(|cell| cell.borrow_mut().take()));
    restore.0.as_mut().map(|replacement| body(replacement))
}

/// Whether a replacement is in progress.
pub(crate) fn is_replacing() -> bool {
    REPLACEMENT.with(|cell| cell.borrow().is_some())
}

/// `body` run in the scope that `enter` makes, on what `enter` returns when a replacement
/// is in progress.
fn scoped<S, T>(enter: impl FnOnce(&mut Replacement) -> S, body: impl FnOnce(Option<S>) -> T) -> T {
    let entered = with_replacement(|replacement| {
        let scope = replacement.scope.len();
        let varying = replacement.varying.len();
        let captured = replacement.captured.clone();
        (enter(replacement), scope, varying, captured)
    });
    let Some((made, scope, varying, captured)) = entered else {
        return body(None);
    };
    let result = body(Some(made));
    with_replacement(|replacement| {
        replacement.scope.truncate(scope);
        replacement.varying.truncate(varying);
        replacement.captured = captured;
    });
    result
}

/// The names to give the binders `names`, which are in one scope, while a replacement is
/// in progress: a new one for each that something in scope refers to.
pub(crate) fn names_avoiding_capture(names: &[Arc<str>]) -> Option<Vec<Arc<str>>> {
    with_replacement(|replacement| replacement.renamed(names))
}

/// `body` run where the binders `names` are, which the copy names `new`.
pub(crate) fn inside_names<T>(names: &[Arc<str>], new: &[Arc<str>], body: impl FnOnce() -> T) -> T {
    let enter = |replacement: &mut Replacement| {
        for (source, name) in names.iter().zip(new) {
            if source != name && replacement.varying.contains(source) {
                replacement.varying.push(name.clone());
            }
            replacement.scope.push(Item {
                source: source.clone(),
                name: name.clone(),
                operator: replacement.found.recursive.get(source).cloned(),
                bound: None,
            });
        }
    };
    scoped(enter, |_| body())
}

/// `body` run on the body of an operator with `params`.
pub(crate) fn inside_parameters<T>(params: &[Arc<str>], body: impl FnOnce() -> T) -> T {
    let enter = |replacement: &mut Replacement| replacement.varying.extend_from_slice(params);
    scoped(enter, |_| body())
}

/// `LET name == binding IN body`, and what the copy has for `binding`.
pub(crate) struct LetDefinition<'a> {
    pub name: &'a Arc<str>,
    pub binding: &'a Expr,
    pub body: &'a Expr,
    pub new_binding: &'a Expr,
}

/// `body` run on the body of `definition`, an operator the copy names `new_name`, and
/// whether it is used in what is primed.
pub(crate) fn inside_operator<T>(
    definition: &LetDefinition,
    new_name: &Arc<str>,
    body: impl FnOnce() -> T,
) -> (T, bool) {
    let enter = |replacement: &mut Replacement| {
        let op_body = match (parameterized_let_op(definition.binding), definition.binding) {
            (Some((_, op_body)), _) => Some(op_body),
            (None, Expr::Lambda(_, op_body)) => Some(op_body.as_ref()),
            _ => None,
        };
        let operator = match (op_body, definition.binding) {
            (Some(op_body), _) => replacement
                .found
                .operators
                .get(&std::ptr::from_ref(op_body))
                .cloned(),
            (None, Expr::Var(alias)) => replacement.primes_of(alias),
            _ => None,
        };
        let is_primed = replacement.is_primed_in(definition.body);
        let bound = is_primed
            .then(|| {
                let is_recursive = parameterized_let_op(definition.new_binding).is_some();
                replacement.bound(new_name, definition.new_binding, is_recursive, false)
            })
            .filter(|bound| {
                !bound.refers_to.is_empty()
                    || !bound.carried.later.is_empty()
                    || replacement.reads_local(&bound.binding)
            });
        if matches!(definition.new_binding, Expr::Lambda(..)) {
            replacement.keep_uncaptured(definition.new_binding);
        }
        replacement.scope.push(Item {
            source: definition.name.clone(),
            name: new_name.clone(),
            operator,
            bound,
        });
        is_primed
    };
    scoped(enter, |is_primed| (body(), is_primed.unwrap_or(false)))
}

/// `body` run on the body of `definition`, a value, and the name the copy has for it:
/// `new_name` when it has one already, or else a new one where `binding` reads an outer
/// `name`, as in `LET a == <<a, a>> IN Set(a, 1)`, or something else in scope refers to
/// one. A function that has a name already is one that uses it. The last value returned is
/// whether the name is replaced where it is primed.
pub(crate) fn inside_value<T>(
    definition: &LetDefinition,
    new_name: Option<Arc<str>>,
    body: impl FnOnce(&Arc<str>) -> T,
) -> (Arc<str>, T, bool) {
    let LetDefinition {
        name, new_binding, ..
    } = *definition;
    let enter = |replacement: &mut Replacement| {
        let operator = match definition.binding {
            Expr::Var(alias) => replacement.primes_of(alias),
            _ => None,
        };
        let is_replaced = replacement.is_primed_in(definition.body)
            && (replacement.reads_variable(new_binding)
                || matches!(new_binding, Expr::FnDef(..)) && replacement.reads_local(new_binding));
        let bound = is_replaced.then(|| {
            let is_recursive = new_name.is_some();
            let name = new_name.as_ref().unwrap_or(name);
            replacement.bound(name, new_binding, is_recursive, !is_recursive)
        });
        let new_name = new_name.unwrap_or_else(|| {
            let is_function = matches!(new_binding, Expr::FnDef(..));
            if replacement.captured.contains(name) || is_function && mentions(new_binding, name) {
                let number = replacement.next_number();
                return numbered(name, number);
            }
            name.clone()
        });
        if is_replaced {
            replacement.varying.push(new_name.clone());
        }
        replacement.scope.push(Item {
            source: name.clone(),
            name: new_name.clone(),
            operator,
            bound,
        });
        (new_name, is_replaced)
    };
    scoped(enter, |entered| {
        let (new_name, is_replaced) = entered.unwrap_or_else(|| (name.clone(), false));
        let result = body(&new_name);
        (new_name, result, is_replaced)
    })
}

/// `argument`, the one at `index` in a call of `operator`, with the names in it replaced by
/// what they stand for when the operator primes it.
pub(crate) fn primed_argument(operator: &Arc<str>, index: usize, argument: Expr) -> Expr {
    with_replacement(|replacement| {
        let primes = replacement.primes_of(operator)?;
        (primes.get(index) == Some(&true)).then(|| replacement.replaced(&argument))?
    })
    .flatten()
    .unwrap_or(argument)
}

/// What `name`, the one in the copy, stands for where it is primed.
pub(crate) fn primed_value(name: &Arc<str>) -> Option<Expr> {
    with_replacement(|replacement| {
        replacement.place(name)?;
        replacement.replaced(&Expr::Var(name.clone()))
    })
    .flatten()
}

/// `operand`, which is evaluated in the next state, with the names in it replaced by what
/// they stand for.
pub(crate) fn primed_operand(operand: Expr) -> Expr {
    with_replacement(|replacement| replacement.replaced(&operand))
        .flatten()
        .unwrap_or(operand)
}

fn numbered(name: &str, number: u64) -> Arc<str> {
    format!("{name}${number}").into()
}

/// `name` with `number`, which leaves what tells the `LET` of a [`is_forward`] name apart.
fn carried_name(name: &str, number: u64) -> Arc<str> {
    match split_forward(name) {
        Some((name, id)) => format!("{name}${number}{id}").into(),
        None => numbered(name, number),
    }
}

impl Replacement {
    fn primes_of(&self, operator: &Arc<str>) -> Option<Primes> {
        match self.scope.iter().rfind(|item| item.source == *operator) {
            Some(item) => item.operator.clone(),
            None => self
                .found
                .recursive
                .get(operator)
                .or_else(|| self.operators.get(operator))
                .cloned(),
        }
    }

    fn is_primed_in(&self, body: &Expr) -> bool {
        self.found.primed.contains(&std::ptr::from_ref(body))
    }

    /// The place in the scope of what `name` stands for in the copy.
    fn place(&self, name: &Arc<str>) -> Option<usize> {
        self.scope
            .iter()
            .rposition(|item| item.name == *name)
            .filter(|place| self.scope[*place].bound.is_some())
    }

    fn renamed(&mut self, names: &[Arc<str>]) -> Vec<Arc<str>> {
        if !names.iter().any(|name| self.is_captured(name)) {
            return names.to_vec();
        }
        let number = self.next_number();
        names
            .iter()
            .map(|name| match self.is_captured(name) {
                true => numbered(name, number),
                false => name.clone(),
            })
            .collect()
    }

    /// Whether a binder of `name` here would capture it. An instance keeps its alias.
    fn is_captured(&self, name: &Arc<str>) -> bool {
        self.captured.contains(name) && !crate::ast::is_let_instance_alias(name)
    }

    fn next_number(&mut self) -> u64 {
        self.last_number += 1;
        self.last_number
    }

    fn reads_variable(&self, binding: &Expr) -> bool {
        match binding {
            Expr::Var(name) => self.varying.contains(name),
            _ => reads_variables(binding, &self.varying, &self.definitions),
        }
    }

    /// Lets no binder inside have a name that `expr` refers to.
    fn keep_uncaptured(&mut self, expr: &Expr) {
        for_each_subexpression(expr, &mut |part| {
            for name in names_of(part) {
                self.capture(name);
            }
        });
    }

    fn capture(&mut self, name: &Arc<str>) {
        if name.as_ref() != PRIMED && !self.captured.contains(name) {
            Rc::make_mut(&mut self.captured).insert(name.clone());
        }
    }

    /// What `name` stands for, defined by `binding`, which `is_recursive` when it uses
    /// `name` itself.
    fn bound(
        &mut self,
        name: &Arc<str>,
        binding: &Expr,
        is_recursive: bool,
        can_be_written: bool,
    ) -> Bound {
        let mut refers_to = Vec::new();
        let mut later = Vec::new();
        let mut size = 0usize;
        for_each_subexpression(binding, &mut |part| {
            size = size.saturating_add(1);
            for used in names_of(part) {
                self.capture(used);
                if is_recursive && used == name {
                    continue;
                }
                if let Some(place) = self.place(used) {
                    size = size.saturating_add(self.size_added(place));
                    refers_to.push(place);
                } else if is_recursive && are_defined_together(used, name) {
                    later.push(used.clone());
                }
            }
        });
        let number = self.next_number();
        Bound {
            binding: binding.clone(),
            refers_to,
            size,
            written: match can_be_written {
                true => OnceCell::new(),
                false => OnceCell::from(None),
            },
            carried: Carried {
                name: carried_name(name, number),
                is_recursive,
                later,
                binding: OnceCell::new(),
            },
        }
    }

    /// How many subexpressions more there are with the name at `place` written out.
    fn size_added(&self, place: usize) -> usize {
        self.scope[place]
            .bound
            .as_ref()
            .map_or(0, |bound| bound.size - 1)
    }

    /// `expr` with the names in it replaced by what they stand for; `None` when there are
    /// none.
    fn replaced(&mut self, expr: &Expr) -> Option<Expr> {
        let mut size = 0usize;
        let mut places = BTreeSet::new();
        for_each_subexpression(expr, &mut |part| {
            size = size.saturating_add(1);
            for place in names_of(part).iter().filter_map(|name| self.place(name)) {
                size = size.saturating_add(self.size_added(place));
                places.insert(place);
            }
        });
        places.retain(|place| mentions(expr, &self.scope[*place].name));
        if places.is_empty() {
            return None;
        }
        self.has_replaced = true;
        let written = match size <= MAX_WRITTEN_SIZE {
            true => self.written_names(places.iter().copied()),
            false => None,
        };
        let replaced = match written {
            Some(subs) => substitute_expr(expr, &subs),
            None => self.inside_lets(expr, places),
        };
        Some(self.repeated_once(replaced))
    }

    /// `argument` with a `LET` for each parameter it repeats more than [`MAX_REPEATED`]
    /// times, `LET p == a IN p + p` for `a + a`, so that the expression a caller passes for
    /// the parameter is written once and does not multiply with every operator it goes
    /// through. A name that may be an operator stays as it is.
    fn repeated_once(&mut self, argument: Expr) -> Expr {
        let mut uses: BTreeMap<&Arc<str>, usize> = BTreeMap::new();
        let mut operators: BTreeSet<&Arc<str>> = BTreeSet::new();
        for_each_subexpression(&argument, &mut |part| {
            match part {
                Expr::Var(name) => *uses.entry(name).or_default() += 1,
                _ => operators.extend(names_of(part)),
            }
            let is_call = matches!(
                part,
                Expr::FnCall(..) | Expr::CustomOp(..) | Expr::QualifiedCall(..) | Expr::Let(..)
            );
            if is_call {
                for_each_part(part, &mut |passed| operators.extend(names_of(passed)));
            }
        });
        let repeated: Vec<Arc<str>> = uses
            .into_iter()
            .filter(|(name, count)| {
                *count > MAX_REPEATED && !operators.contains(name) && self.is_parameter(name)
            })
            .map(|(name, _)| name.clone())
            .collect();
        repeated.into_iter().fold(argument, |argument, name| {
            let number = self.next_number();
            let once = numbered(&name, number);
            let argument = substitute_expr(&argument, &[(name.clone(), Expr::Var(once.clone()))]);
            if !self::uses(&argument, &once) {
                return argument;
            }
            Expr::Let(once, Box::new(Expr::Var(name)), Box::new(argument))
        })
    }

    /// Whether `binding` has a parameter or a name of a `LET` around it: an operator or a
    /// function that reads one is evaluated where it is used, where an operator that is
    /// called may have a binder of the same name.
    fn reads_local(&self, binding: &Expr) -> bool {
        let is_local = |name: &Arc<str>| {
            self.is_parameter(name) || self.scope.iter().any(|item| item.name == *name)
        };
        let mut reads = false;
        for_each_subexpression(binding, &mut |part| {
            reads = reads || names_of(part).iter().any(is_local);
        });
        reads
    }

    fn is_parameter(&self, name: &Arc<str>) -> bool {
        self.varying[self.variables..].contains(name)
    }

    /// What to put for the names at `places` to write out what they stand for.
    fn written_names(&self, places: impl Iterator<Item = usize>) -> Option<Vec<(Arc<str>, Expr)>> {
        places
            .map(|place| {
                let written = self.written(place)?;
                Some((self.scope[place].name.clone(), written.as_ref().clone()))
            })
            .collect()
    }

    fn written(&self, place: usize) -> Option<Rc<Expr>> {
        let bound = self.scope[place].bound.as_ref()?;
        bound
            .written
            .get_or_init(|| match (&bound.binding, bound.refers_to.as_slice()) {
                (Expr::Var(_), [place]) => {
                    stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || self.written(*place))
                }
                (binding, places) => {
                    let subs = stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || {
                        self.written_names(places.iter().copied())
                    })?;
                    Some(Rc::new(substitute_expr(binding, &subs)))
                }
            })
            .clone()
    }

    /// `expr` inside `LET`s for the names at `places` and for those they refer to, each
    /// under the name of [`Carried`]. A name for another name needs none.
    fn inside_lets(&self, expr: &Expr, places: BTreeSet<usize>) -> Expr {
        let written = match (expr, places.first()) {
            (Expr::Var(_), Some(place)) => self.carried_value(*place),
            _ => None,
        };
        let result = match written {
            Some(value) => value.as_ref().clone(),
            None => substitute_expr(expr, &self.carried_names(places.iter().copied())),
        };
        let mut pending: Vec<usize> = places.iter().copied().collect();
        let mut needed = places;
        while let Some(bound) = pending.pop().and_then(|place| self.bound_at(place)) {
            let later = bound
                .carried
                .later
                .iter()
                .filter_map(|name| self.place(name));
            for place in bound.refers_to.iter().copied().chain(later) {
                if needed.insert(place) {
                    pending.push(place);
                }
            }
        }
        needed.into_iter().rev().fold(result, |inner, place| {
            let Some((bound, binding)) = self.bound_at(place).zip(self.carried(place)) else {
                return inner;
            };
            let name = &bound.carried.name;
            if !is_forward(name) && !uses(&inner, name) {
                return inner;
            }
            Expr::Let(
                name.clone(),
                Box::new(binding.as_ref().clone()),
                Box::new(inner),
            )
        })
    }

    /// The definition of the name at `place` when it can stand for the name.
    fn carried_value(&self, place: usize) -> Option<Rc<Expr>> {
        let bound = self.bound_at(place)?;
        let is_value = !bound.carried.is_recursive
            && !matches!(bound.binding, Expr::Lambda(..))
            && parameterized_let_op(&bound.binding).is_none();
        is_value.then(|| self.carried(place))?
    }

    fn bound_at(&self, place: usize) -> Option<&Bound> {
        self.scope[place].bound.as_ref()
    }

    /// What to put for the names at `places` in the `LET`s of [`Self::inside_lets`].
    fn carried_names(&self, places: impl Iterator<Item = usize>) -> Vec<(Arc<str>, Expr)> {
        places
            .filter_map(|place| {
                let carried = &self.bound_at(place)?.carried;
                let is_name = |value: &Rc<Expr>| matches!(**value, Expr::Var(_));
                let used = match self.carried_value(place).filter(is_name) {
                    Some(other) => other.as_ref().clone(),
                    None => Expr::Var(carried.name.clone()),
                };
                Some((self.scope[place].name.clone(), used))
            })
            .collect()
    }

    /// The definition of the name at `place` in the `LET`s of [`Self::inside_lets`], which
    /// is kept once everything it uses is defined.
    fn carried(&self, place: usize) -> Option<Rc<Expr>> {
        let bound = self.bound_at(place)?;
        let carried = &bound.carried;
        if let Some(binding) = carried.binding.get() {
            return Some(binding.clone());
        }
        let itself = carried.is_recursive.then_some(place);
        let later = carried.later.iter().filter_map(|name| self.place(name));
        let names: BTreeSet<usize> = itself
            .into_iter()
            .chain(bound.refers_to.iter().copied())
            .chain(later)
            .collect();
        let subs = self.carried_names(names.into_iter());
        let binding = Rc::new(substitute_expr(&bound.binding, &subs));
        let is_complete = carried.later.iter().all(|name| self.place(name).is_some());
        Some(match is_complete {
            true => carried.binding.get_or_init(|| binding).clone(),
            false => binding,
        })
    }
}

/// Everything `spec` checks besides its definitions, and whether it is an action whose
/// disjuncts have names.
fn checked_expressions(spec: &mut Spec) -> impl Iterator<Item = (bool, &mut Expr)> {
    let fairness = spec.fairness.iter_mut().flat_map(|constraint| {
        let (FairnessConstraint::Weak(subscript, action)
        | FairnessConstraint::Strong(subscript, action)) = constraint;
        [(false, subscript), (true, action)]
    });
    let quantified = spec.quantified_fairness.iter_mut();
    let properties = spec.liveness_properties.iter_mut();
    let formulas = spec
        .init
        .iter_mut()
        .chain(&mut spec.invariants)
        .chain(properties.map(|property| &mut property.formula));
    let actions = spec.next.iter_mut();
    actions
        .chain(quantified.map(|(_, _, body)| body))
        .map(|action| (true, action))
        .chain(formulas.map(|formula| (false, formula)))
        .chain(fairness)
}

/// Replaces the primed `LET` names in everything `spec` checks.
pub(crate) fn substitute_in_spec(spec: &mut Spec) {
    let definitions = Rc::new(std::mem::take(&mut spec.definitions));
    let replaced = substitute_in_definitions(spec, &definitions);
    spec.definitions = Rc::unwrap_or_clone(definitions);
    for (name, body) in replaced {
        if let Some((_, written)) = spec.definitions.get_mut(&name) {
            *written = Arc::new(body);
        }
    }
}

/// [`substitute_in_spec`] for a `spec` whose definitions are `definitions`, which returns
/// the new bodies of those that change.
fn substitute_in_definitions(
    spec: &mut Spec,
    definitions: &Rc<Definitions>,
) -> Vec<(Arc<str>, Expr)> {
    let vars = spec.vars.clone();
    let outline = |expr: &Expr| {
        Some(Outline::of(expr, &vars, definitions)).filter(Outline::may_prime_a_value)
    };
    let defined: Vec<(&Arc<str>, Outline)> = definitions
        .iter()
        .filter_map(|(name, (_, body))| Some((name, outline(body)?)))
        .collect();
    let checked: Vec<Option<Outline>> = checked_expressions(spec)
        .map(|(_, expr)| outline(expr))
        .collect();
    let used: BTreeSet<Arc<str>> = defined
        .iter()
        .map(|(_, outline)| outline)
        .chain(checked.iter().flatten())
        .flat_map(|outline| outline.operators.iter().cloned())
        .collect();
    let operators = Rc::new(priming_operators(used, &vars, definitions));
    let named = NamedBodies::new(definitions);
    let substitute = |expr: &Expr, params: &[Arc<str>], outline: &Outline| {
        let (_, found) = Analysis::of(params, expr, &operators);
        if found.primed.is_empty() {
            return None;
        }
        let replacement = Replacement {
            operators: operators.clone(),
            definitions: definitions.clone(),
            found,
            varying: vars.iter().chain(params).cloned().collect(),
            variables: vars.len(),
            scope: Vec::new(),
            captured: Rc::default(),
            last_number: outline.last_number,
            has_replaced: false,
        };
        replacing(expr, replacement)
    };
    for ((is_action, expr), outline) in checked_expressions(spec).zip(&checked) {
        if let Some(outline) = outline
            && let Some(replaced) = substitute(expr, &[], outline)
        {
            *expr = match is_action {
                true => with_action_names(expr, replaced, &named),
                false => replaced,
            };
        }
    }
    defined
        .iter()
        .filter_map(|(name, outline)| {
            let (params, body) = definitions.get(*name)?;
            let replaced = substitute(body, params, outline)?;
            let replaced = match defines_temporal(body, definitions) {
                true => replaced,
                false => with_action_names(body, replaced, &named),
            };
            Some(((*name).clone(), replaced))
        })
        .collect()
}

/// The copy of `expr` that `replacement` makes; `None` when it replaces nothing.
fn replacing(expr: &Expr, replacement: Replacement) -> Option<Expr> {
    suspended(|| {
        REPLACEMENT.with(|cell| *cell.borrow_mut() = Some(Box::new(replacement)));
        let copy = substitute_expr(expr, &[]);
        with_replacement(|replacement| replacement.has_replaced)?.then_some(copy)
    })
}

/// A number that equal expressions share, for `expr` and for the body of each `LET` that
/// it starts with, the outermost first.
fn digests(expr: &Expr) -> VecDeque<u64> {
    let digest = |expr: &Expr| {
        let mut size = 0u64;
        let mut hasher = Fnv::new();
        for_each_subexpression(expr, &mut |part| {
            size += 1;
            for name in names_of(part).iter().chain(names_bound(part)) {
                hasher.write(name.as_bytes());
            }
            if let Expr::Lit(value) = part {
                value.hash(&mut hasher);
            }
        });
        hasher.write_u64(size);
        hasher.finish()
    };
    let mut lets = Vec::new();
    let mut inner = expr;
    while let Expr::Let(name, binding, body) = inner {
        lets.push((name, digest(binding)));
        inner = body;
    }
    let mut last = digest(inner);
    let mut digests = VecDeque::from([last]);
    for named in lets.into_iter().rev() {
        let mut hasher = Fnv::new();
        (named, last).hash(&mut hasher);
        last = hasher.finish();
        digests.push_front(last);
    }
    digests
}

/// The names of definitions by a digest of their bodies.
type NamesByDigest<'a> = HashMap<u64, Vec<&'a Arc<str>>>;

/// The definitions of a spec by the first of the [`digests`] of their bodies, to find the
/// one an expression is a call of.
struct NamedBodies<'a> {
    definitions: &'a Definitions,
    by_digest: OnceCell<NamesByDigest<'a>>,
}

impl<'a> NamedBodies<'a> {
    fn new(definitions: &'a Definitions) -> Self {
        Self {
            definitions,
            by_digest: OnceCell::new(),
        }
    }

    /// The operator that `expr` is a call of, as [`called_operator`] finds it.
    fn called_by(&self, expr: &Expr) -> Option<Arc<str>> {
        let by_digest = self.by_digest.get_or_init(|| {
            let mut by_digest = NamesByDigest::new();
            for (name, (_, body)) in self.definitions {
                by_digest.entry(digests(body)[0]).or_default().push(name);
            }
            by_digest
        });
        let digests = digests(expr);
        called_operator(expr, |arities, depth, body| {
            by_digest
                .get(&digests[depth])?
                .iter()
                .find(|name| {
                    let (params, written) = &self.definitions[**name];
                    arities.contains(&params.len()) && written.as_ref() == body
                })
                .map(|name| (*name).clone())
        })
    }
}

/// `replaced`, which was `written`, with a label on each of its disjuncts that no longer
/// looks like the call of an operator that it was, so its steps keep the operator's name.
fn with_action_names(written: &Expr, replaced: Expr, named: &NamedBodies) -> Expr {
    match (written, replaced) {
        (Expr::Or(left, right), Expr::Or(new_left, new_right)) => Expr::Or(
            Box::new(with_action_names(left, *new_left, named)),
            Box::new(with_action_names(right, *new_right, named)),
        ),
        (Expr::Exists(_, _, body), Expr::Exists(var, domain, new_body)) => Expr::Exists(
            var,
            domain,
            Box::new(with_action_names(body, *new_body, named)),
        ),
        (_, replaced) if *written != replaced => match named.called_by(written) {
            Some(name) => Expr::LabeledAction(name, Box::new(replaced)),
            None => replaced,
        },
        (_, replaced) => replaced,
    }
}
