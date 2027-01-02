use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::ast::{Expr, InstanceDecl};
use crate::eval::{Definitions, STACK_GROWTH, STACK_RED_ZONE, mentions};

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

/// Whether `expr` names `operator`, directly, in what it primes or through the definitions of
/// `scope`.
fn reaches_operator(expr: &Expr, operator: &Arc<str>, scope: &Definitions) -> bool {
    let names = |e: &Expr| matches!(e, Expr::Var(name) | Expr::FnCall(name, _) if name == operator);
    let through = |e: &Expr| crate::eval::refers_through_definitions(e, scope, &names);
    let primes = |e: &Expr| matches!(e, Expr::Prime(name) if name == operator || through(&Expr::Var(name.clone())));
    mentions(expr, operator)
        || through(expr)
        || crate::eval::refers_through_definitions(expr, scope, &primes)
}

/// Whether `expr` names `operator`, directly or in what it primes, and not another of the
/// same name that is defined inside `expr`.
pub(crate) fn uses_operator(expr: &Expr, operator: &Arc<str>) -> bool {
    mentions(expr, operator)
        || crate::eval::visit_subexpressions(expr, &|part| match part {
            Expr::Prime(name) => name == operator,
            Expr::Unchanged(names) => names.contains(operator),
            _ => false,
        })
}

/// Whether a `LET` operator's `name` is an identifier, which [`reaches_operator`] finds,
/// rather than an infix operator or the alias of an instance.
fn is_identifier(name: &str) -> bool {
    name.starts_with(|c: char| c.is_alphabetic() || c == '_')
        && !crate::ast::is_let_instance_alias(name)
}

/// `LET operator == binding IN body`, or `body` alone when it does not use `operator`,
/// directly, through the definitions of `scope` or through an instance that a `LET` declares.
pub(crate) fn bind_let_operator(
    operator: &Arc<str>,
    binding: &Expr,
    body: Expr,
    scope: &Definitions,
) -> Expr {
    let is_read = is_read_by_instance(operator, &body) && uses_let_instance(&body);
    if is_identifier(operator) && !is_read && !reaches_operator(&body, operator, scope) {
        return body;
    }
    Expr::Let(operator.clone(), Box::new(binding.clone()), Box::new(body))
}

/// What the binders of an expression are named while it is substituted into.
enum Binders {
    /// As they are, unless a replacement refers to the name.
    Kept,
    /// Each by a name of its own: the name as written and how many binders are around it,
    /// counted from the number here, so no binder has the name of one it is inside of.
    Distinct(usize),
    /// Each by the number alone of the name of [`Binders::Distinct`], so that expressions that
    /// differ in the names of their binders are equal.
    Numbered(usize),
    /// Each by the name `written` gives for it, unless one of the binders `around`, given by
    /// the name before and after, has it and is used inside.
    Written {
        written: std::rc::Rc<BTreeMap<Arc<str>, Arc<str>>>,
        around: Vec<(Arc<str>, Arc<str>)>,
    },
    /// Each by the name the separation gives for it.
    Separate(std::rc::Rc<crate::scopes::Separation>),
    /// Each that an instance a `LET` of the definition declares can read by the name of its
    /// own that the scopes give.
    Owned(std::rc::Rc<crate::scopes::InstanceScopes>),
}

/// How [`names_for`] names binders. `is_run` during the evaluation, when the instances of the
/// run are loaded ([`renamed_instance`]).
struct Naming {
    binders: Binders,
    is_run: bool,
}

const AS_WRITTEN: Naming = Naming {
    binders: Binders::Kept,
    is_run: false,
};

thread_local! {
    static NAMING: std::cell::RefCell<Naming> = const { std::cell::RefCell::new(AS_WRITTEN) };
}

/// Restores the way binders were named before [`naming_binders`] when dropped.
struct RestoreNaming(Naming);

impl Drop for RestoreNaming {
    fn drop(&mut self) {
        let previous = std::mem::replace(&mut self.0, AS_WRITTEN);
        NAMING.with(|cell| *cell.borrow_mut() = previous);
    }
}

fn naming_binders<T>(binders: Binders, body: impl FnOnce() -> T) -> T {
    let is_run = matches!(binders, Binders::Distinct(level) if level >= CALL_LEVELS);
    naming_as(Naming { binders, is_run }, body)
}

fn naming_as<T>(naming: Naming, body: impl FnOnce() -> T) -> T {
    let _restore = RestoreNaming(NAMING.with(|cell| cell.replace(naming)));
    body()
}

/// What separates the name as written from the number in a name of
/// [`Binders::Distinct`].
const LEVEL: &str = "$$";

/// The number of binders that must be counted before a binder inside the one of `name`.
pub(crate) fn level_inside(name: &str) -> usize {
    if !name.contains('$') {
        return 0;
    }
    name.rsplit_once(LEVEL)
        .and_then(|(_, level)| level.parse::<usize>().ok())
        .map_or(0, |level| level + 1)
}

/// `name` as it was before [`Binders::Distinct`]. The infix operator `$$` has no level.
pub(crate) fn name_without_level(name: &str) -> &str {
    match name.rsplit_once(LEVEL) {
        Some((name, level)) if !level.is_empty() => name,
        _ => name,
    }
}

/// `name`, one [`name_without_level`] gives, with the number `level`.
pub(crate) fn name_at_level(name: &str, level: usize) -> Arc<str> {
    format!("{name}{LEVEL}{level}").into()
}

/// What a name has behind [`LEVEL`] when a call treats it as a state variable.
const AS_VARIABLE: &str = "v";

/// The name of a parameter `name` that a call treats as the state variable `number`.
pub(crate) fn name_as_variable(name: &str, number: usize) -> Arc<str> {
    let written = name_without_level(name);
    crate::intern::intern(&format!("{written}{LEVEL}{AS_VARIABLE}{number}"))
}

/// Whether `name` is one that [`name_as_variable`] gives.
pub(crate) fn is_named_as_variable(name: &str) -> bool {
    name.split_once(LEVEL)
        .is_some_and(|(_, level)| level.starts_with(AS_VARIABLE))
}

/// What tells the name of a binder that a `LET` instance can read from every other name of the
/// run, before the module and a number.
pub(crate) const OWNED: &str = "$_";

/// The name of the binder `name` of the module `module` that no other has: the `number`th.
pub(crate) fn owned_name(name: &str, module: &str, number: usize) -> Arc<str> {
    format!("{name}{OWNED}{}_{number}", module.replace('!', ".")).into()
}

/// Whether no instance a `LET` declares has a part in replacing `names` in `body` by `values`.
pub(crate) fn is_free_of_let_instances(names: &[Arc<str>], body: &Expr, values: &[Expr]) -> bool {
    !has_let_instance()
        || !names.iter().any(|name| is_owned(name))
            && !uses_let_instance(body)
            && !values.iter().any(uses_let_instance)
}

/// Whether `name` is one [`owned_name`] gives, or one made from it for a call: a name that
/// means the same binder in every text, also in one that an instance brings from elsewhere.
pub(crate) fn is_owned(name: &str) -> bool {
    name.contains(OWNED)
}

/// The parameter of the `LAMBDA` that the parser writes for an operator given by name, which
/// no name of a module can be.
pub(crate) const ELEMENT: &str = "$element";

/// The second parameter of such a `LAMBDA`.
const SECOND_ELEMENT: &str = "$element2";

/// Whether the name of a binder is one a module writes, [`ELEMENT`] or the name of an old
/// value, which can be exchanged for another, rather than one the parser or an instance gives a
/// meaning.
pub(crate) fn is_exchangeable(name: &str) -> bool {
    is_identifier(name) && !name.ends_with('$')
        || crate::ast::infix_symbol(name).is_some()
        || name.starts_with(ELEMENT)
        || crate::ast::is_old_value_name(name)
}

/// The names to give the binders of `names`, which are in one scope around `inside`, when
/// their naming does not depend on what is substituted; `None` when they are
/// [`Binders::Kept`].
fn names_for(names: &[Arc<str>], inside: &[&Expr]) -> Option<Vec<Arc<str>>> {
    NAMING.with(|cell| new_names(&cell.borrow().binders, names, inside))
}

/// `names` with the numbers from `level` on behind what `kept` leaves of each.
fn numbered(names: &[Arc<str>], level: usize, kept: fn(&str) -> &str) -> Vec<Arc<str>> {
    names
        .iter()
        .enumerate()
        .map(|(index, name)| match is_exchangeable(name) {
            true => name_at_level(kept(name), level + index),
            false => name.clone(),
        })
        .collect()
}

fn new_names(binders: &Binders, names: &[Arc<str>], inside: &[&Expr]) -> Option<Vec<Arc<str>>> {
    match binders {
        Binders::Kept => crate::primed_bindings::names_avoiding_capture(names),
        Binders::Distinct(level) => Some(numbered(names, *level, name_without_level)),
        Binders::Numbered(level) => Some(numbered(names, *level, |_| "")),
        Binders::Written { written, around } => Some(
            names
                .iter()
                .map(|name| {
                    let is_free = |name: &&Arc<str>| {
                        !around.iter().any(|(old, new)| {
                            new == *name && inside.iter().any(|expr| mentions(expr, old))
                        })
                    };
                    written.get(name).filter(is_free).unwrap_or(name).clone()
                })
                .collect(),
        ),
        Binders::Separate(separation) => Some(separation.names(names, inside)),
        Binders::Owned(scopes) => Some(scopes.names(names, inside)),
    }
}

/// Whether a module read so far has a `LET` that declares an instance, so that the specs
/// without one are not searched for its uses at each call.
static HAS_LET_INSTANCE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Records that a `LET` of a module declares an instance.
pub(crate) fn declares_let_instance() {
    HAS_LET_INSTANCE.store(true, std::sync::atomic::Ordering::Release);
}

/// Whether a module read so far has a `LET` that declares an instance.
pub(crate) fn has_let_instance() -> bool {
    HAS_LET_INSTANCE.load(std::sync::atomic::Ordering::Acquire)
}

/// Whether `expr` primes a use of an instance a `LET` declares, `(M!Op)'`.
fn primes_let_instance(expr: &Expr) -> bool {
    crate::eval::visit_subexpressions(expr, &|part| {
        matches!(part, Expr::Let(name, operand, _) if name.as_ref() == PRIMED
            && uses_let_instance(operand))
    })
}

/// Whether `expr` uses an instance a `LET` declares, also in the body of a `LET` operator.
pub(crate) fn uses_let_instance(expr: &Expr) -> bool {
    has_let_instance() && crate::eval::visit_subexpressions(expr, &crate::eval::names_let_instance)
}

/// The definitions around the part that [`with_definitions`] is at, without those of the
/// `LET`s in it when they are complete.
struct Around {
    definitions: Named,
    is_complete: bool,
}

thread_local! {
    static DEFINED: std::cell::RefCell<Option<Around>> = const { std::cell::RefCell::new(None) };
}

/// `body`, whose binders each have a name of their own, with the definitions of its `LET`s
/// also inside the parts that are evaluated in the next state and use an instance a `LET`
/// declares: `LET y == x IN (M!Op)'` becomes `LET y == x IN (LET y == x IN M!Op)'`. The
/// instance reads `y` by its name, and what the outer `LET` binds it to is of the current
/// state.
pub(crate) fn defined_in_next_state(body: &Expr) -> Expr {
    let around = Around {
        definitions: Vec::new(),
        is_complete: false,
    };
    with_definitions(around, body)
}

/// `body`, the text of an operator that `arguments` are given to, with these also inside the
/// parts that are evaluated in the next state and use an instance a `LET` declares, apart from
/// one that primes something, whose value is that of the next state.
fn arguments_in_next_state(arguments: &[(Arc<str>, Expr)], body: &Expr) -> Expr {
    let is_of_state = |(_, argument): &&(Arc<str>, Expr)| {
        !crate::eval::holds_prime(argument, &Definitions::new())
    };
    let around = Around {
        definitions: arguments.iter().filter(is_of_state).cloned().collect(),
        is_complete: true,
    };
    with_definitions(around, body)
}

fn with_definitions(around: Around, body: &Expr) -> Expr {
    let outer = DEFINED.with(|cell| cell.replace(Some(around)));
    let defined = substitute_expr(body, &[]);
    DEFINED.with(|cell| cell.replace(outer));
    defined
}

fn is_defining_in_next_state() -> bool {
    DEFINED.with(|cell| cell.borrow().is_some())
}

/// `body` run inside `LET name == binding`.
fn inside_definition<T>(name: &Arc<str>, binding: &Expr, body: impl FnOnce() -> T) -> T {
    let is_added = DEFINED.with(|cell| match &mut *cell.borrow_mut() {
        Some(around)
            if !around.is_complete
                && name.as_ref() != PRIMED
                && !crate::eval::holds_prime(binding, &Definitions::new()) =>
        {
            around.definitions.push((name.clone(), binding.clone()));
            true
        }
        _ => false,
    });
    let result = body();
    if is_added {
        DEFINED.with(|cell| {
            let mut around = cell.borrow_mut();
            around.as_mut().and_then(|around| around.definitions.pop())
        });
    }
    result
}

/// `operand`, evaluated in the next state, inside the definitions around it that it can read;
/// `None` if it uses no instance that a `LET` declares.
fn with_definitions_around(operand: &Expr) -> Option<Expr> {
    DEFINED.with(|cell| {
        let defined = cell.borrow();
        let inside = defined.as_ref()?.definitions.iter().rev().fold(
            operand.clone(),
            |inside, (name, binding)| match uses_let_instance(&inside)
                || uses_operator(&inside, name)
            {
                true => Expr::Let(name.clone(), Box::new(binding.clone()), Box::new(inside)),
                false => inside,
            },
        );
        uses_let_instance(&inside).then_some(inside)
    })
}

/// Whether `name` is an operator or function of a `LET` around the part that
/// [`defined_in_next_state`] is at.
fn is_defined_around(name: &Arc<str>) -> bool {
    DEFINED.with(|cell| {
        let defined = cell.borrow();
        let mut definitions = defined.iter().flat_map(|around| &around.definitions);
        definitions.any(|(defined, binding)| {
            let is_operator = matches!(binding, Expr::FnDef(..))
                || crate::eval::parameterized_let_op(binding).is_some();
            defined == name && is_operator
        })
    })
}

/// `body` run inside the binders of `names`, whose names from [`names_for`] are `new`.
fn inside_binders<T>(names: &[Arc<str>], new: &[Arc<str>], body: impl FnOnce() -> T) -> T {
    let enter = |cell: &std::cell::RefCell<Naming>| match &mut cell.borrow_mut().binders {
        Binders::Kept | Binders::Separate(_) | Binders::Owned(_) => {}
        Binders::Distinct(level) | Binders::Numbered(level) => *level += names.len(),
        Binders::Written { around, .. } => {
            around.extend(names.iter().cloned().zip(new.iter().cloned()));
        }
    };
    let leave = |cell: &std::cell::RefCell<Naming>| match &mut cell.borrow_mut().binders {
        Binders::Kept | Binders::Separate(_) | Binders::Owned(_) => {}
        Binders::Distinct(level) | Binders::Numbered(level) => *level -= names.len(),
        Binders::Written { around, .. } => around.truncate(around.len() - names.len()),
    };
    NAMING.with(enter);
    let result = crate::primed_bindings::inside_names(names, new, body);
    NAMING.with(leave);
    result
}

/// `subs` without those that replace one of `names`, which a binder hides in its body.
fn apart_from<'a>(subs: &'a [Argument], names: &[Arc<str>]) -> std::borrow::Cow<'a, [Argument]> {
    match subs.iter().any(|(target, _)| names.contains(target)) {
        true => subs
            .iter()
            .filter(|(target, _)| !names.contains(target))
            .cloned()
            .collect(),
        false => std::borrow::Cow::Borrowed(subs),
    }
}

/// `subs`, none of which replaces one of `names`, with each of `names` replaced by the
/// name at its place in `new`.
fn with_names(
    subs: &[(Arc<str>, Expr)],
    names: &[Arc<str>],
    new: &[Arc<str>],
) -> Vec<(Arc<str>, Expr)> {
    let renamed = names.iter().zip(new).filter(|(name, new)| name != new);
    subs.iter()
        .cloned()
        .chain(renamed.map(|(name, new)| (name.clone(), Expr::Var(new.clone()))))
        .collect()
}

/// The operator `params` `body` with `subs` applied to its body, and each of its
/// parameters, binders and `LET` operators under a name of its own. `level` is at least
/// [`level_inside`] each name of that kind that `subs` refers to, so nothing is captured,
/// neither a name a replacement uses nor one it reaches through the definition of an
/// operator it names.
pub(crate) fn with_distinct_binders(
    params: &[Arc<str>],
    body: &Expr,
    subs: &[(Arc<str>, Expr)],
    level: usize,
) -> (Vec<Arc<str>>, Expr) {
    naming_binders(Binders::Distinct(level), || {
        substitute_operator(params, body, subs)
    })
}

/// The operator `params` `body` with each of its parameters, binders and `LET` operators named by
/// how many are around it: two operators that differ only in these names become equal.
pub(crate) fn with_numbered_binders(params: &[Arc<str>], body: &Expr) -> (Vec<Arc<str>>, Expr) {
    naming_binders(Binders::Numbered(0), || {
        substitute_operator(params, body, &[])
    })
}

/// The first number of the names [`applied`] gives: more than the binders a spec can hold,
/// which are counted from 0 when it is read.
const CALL_LEVELS: usize = 1 << 31;

/// `body` of an operator called during the evaluation, with `subs`, the arguments of the
/// call for its parameters. An argument can use a `LET` operator defined around the call,
/// which reads names looked up where it is used, so each binder of `body` and of the
/// arguments gets a name no call around this one gave: the names of a call that an argument
/// or a `LET` body brings here have smaller numbers.
///
/// The parameters that `body` reads through an instance a `LET` declares are given a name of
/// their own too, bound to their arguments by the `LET`s around the result. So are those
/// that [`is_only_bound`] holds for, which are not replaced in the text.
pub(crate) fn applied(body: &Expr, subs: &[(Arc<str>, Expr)]) -> Expr {
    let (called, read) = called(body, subs, &|entry| is_only_bound(entry, body));
    read.into_iter().rev().fold(called, |inner, (name, value)| {
        Expr::Let(name, Box::new(value), Box::new(inner))
    })
}

/// A parameter and the argument for it.
type Argument = (Arc<str>, Expr);

/// [`applied`] without the `LET`s, and what they bind; `is_only_bound` tells which parameters
/// are not replaced in the text.
pub(crate) fn called(
    body: &Expr,
    subs: &[(Arc<str>, Expr)],
    is_only_bound: &dyn Fn(&Argument) -> bool,
) -> (Expr, Vec<(Arc<str>, Expr)>) {
    if is_only_replaced(body) && subs.iter().all(|(_, argument)| is_only_replaced(argument)) {
        return (
            naming_as(COPYING, || substitute_expr(body, subs)),
            Vec::new(),
        );
    }
    let level = subs
        .iter()
        .map(|(_, argument)| crate::eval::highest_level_inside(argument))
        .fold(crate::eval::highest_level_inside(body), usize::max)
        .max(CALL_LEVELS);
    let is_read = |(param, _): &(Arc<str>, Expr)| is_read_by_instance(param, body);
    if !subs
        .iter()
        .any(|entry| is_read(entry) || is_only_bound(entry))
    {
        return (with_distinct_binders(&[], body, subs, level).1, Vec::new());
    }
    let read: Vec<(Arc<str>, Arc<str>, Expr)> = subs
        .iter()
        .filter(|entry| {
            !matches!(entry.1, Expr::Var(_))
                && is_read(entry)
                && crate::eval::let_instance_reads(body, &entry.0)
                || is_only_bound(entry)
        })
        .enumerate()
        .map(|(index, (param, argument))| {
            let new = name_at_level(name_without_level(param), level + index);
            (param.clone(), new, argument.clone())
        })
        .collect();
    let level = level + read.len();
    let renames: Vec<(Arc<str>, Expr)> = read
        .iter()
        .map(|(param, new, _)| (param.clone(), Expr::Var(new.clone())))
        .collect();
    let renamed = match renames.is_empty() {
        true => body.clone(),
        false => with_distinct_binders(&[], body, &renames, level).1,
    };
    let subs: Vec<(Arc<str>, Expr)> = subs
        .iter()
        .filter(|entry| !is_only_bound(entry))
        .map(
            |(param, argument)| match read.iter().find(|(read, ..)| read == param) {
                Some((_, new, _)) => (new.clone(), argument.clone()),
                None => (param.clone(), argument.clone()),
            },
        )
        .collect();
    let level = crate::eval::highest_level_inside(&renamed).max(level);
    let called = with_distinct_binders(&[], &renamed, &subs, level).1;
    let bound: Named = read
        .into_iter()
        .map(|(_, new, value)| (new, let_binding(&value)))
        .collect();
    let called = match !bound.is_empty() && primes_let_instance(&called) {
        true => arguments_in_next_state(&bound, &called),
        false => called,
    };
    (called, bound)
}

/// Whether a call only replaces names in `expr`, its operator or an argument, with nothing to
/// give a name of its own: no instance reads a name there, and no binder is around something
/// that could read the name it binds after the call, a parameter or an operator. The
/// parameters of `expr` itself, a `LAMBDA`, are replaced when it is called.
fn is_only_replaced(expr: &Expr) -> bool {
    let is_around = |names: &[Arc<str>], scope: &Expr| {
        crate::eval::visit_subexpressions(scope, &|part| match part {
            Expr::Var(name) | Expr::Prime(name) | Expr::FnCall(name, _) => !names.contains(name),
            Expr::CustomOp(..) | Expr::Unchanged(_) => true,
            _ => false,
        })
    };
    let expr = match expr {
        Expr::Lambda(_, body) => body,
        _ => expr,
    };
    !crate::eval::visit_subexpressions(expr, &|part| match part {
        Expr::Forall(name, _, scope)
        | Expr::Exists(name, _, scope)
        | Expr::Choose(name, _, scope)
        | Expr::ChooseUnbounded(name, scope)
        | Expr::FnDef(name, _, scope)
        | Expr::SetFilter(name, _, scope)
        | Expr::SetMap(name, _, scope) => is_around(std::slice::from_ref(name), scope),
        Expr::Lambda(params, scope) => is_around(params, scope),
        Expr::Let(..) | Expr::QualifiedCall(..) | Expr::InstanceEnabled(..) => true,
        Expr::Var(name) | Expr::FnCall(name, _) => crate::ast::is_let_instance_alias(name),
        _ => false,
    })
}

/// Whether the argument of `body` for a parameter is bound by a `LET` and not put in the text
/// too: a `LAMBDA` that an instance a `LET` declares reads, whose text calls inside one
/// another would double each time, or one that [`is_costly_to_copy`].
fn is_only_bound(entry: &(Arc<str>, Expr), body: &Expr) -> bool {
    let (param, argument) = entry;
    matches!(argument, Expr::Lambda(..)) && crate::eval::let_instance_reads(body, param)
        || is_costly_to_copy(entry, body)
}

/// Whether the argument of `body` for a parameter is to be bound by a `LET` only: it uses an
/// instance a `LET` declares, which takes a search of the instances to evaluate, and `body`
/// can evaluate the parameter more than once. Calls inside one another would each repeat
/// those inside them otherwise.
fn is_costly_to_copy((param, argument): &(Arc<str>, Expr), body: &Expr) -> bool {
    let is_value = !matches!(argument, Expr::Var(_) | Expr::Lambda(..) | Expr::Lit(_));
    is_value
        && uses_let_instance(argument)
        && !matches!(argument, Expr::QualifiedCall(_, _, args) if args.is_empty())
        && can_repeat(param, body)
        && !crate::eval::primes_parameter(
            body,
            std::slice::from_ref(param),
            &crate::eval::Definitions::new(),
        )
}

/// Whether `body` can evaluate `name` more than once: it has it twice, or a binder that may
/// be around it.
fn can_repeat(name: &Arc<str>, body: &Expr) -> bool {
    let uses = std::cell::Cell::new(0);
    crate::eval::visit_subexpressions(body, &|part| {
        if matches!(part, Expr::Var(used) if used == name) {
            uses.set(uses.get() + 1);
        }
        uses.get() > 1
    });
    uses.get() > 1 || uses.get() == 1 && !crate::eval::binder_names(body).is_empty()
}

/// What a `LET` binds a parameter to for `argument`: the operator that a `LAMBDA` stands for,
/// and any other argument as it is.
pub(crate) fn let_binding(argument: &Expr) -> Expr {
    match argument {
        Expr::Lambda(params, body) => {
            let params = params.iter().cloned().map(Expr::Var).collect();
            Expr::Let(
                "_params".into(),
                Box::new(Expr::TupleLit(params)),
                body.clone(),
            )
        }
        value => value.clone(),
    }
}

/// What separates the alias of an instance a `LET` declares from the names a copy of it
/// reads instead of others, `from=to` each, in the alias of the copy.
const RENAMED: &str = "@=";

/// The alias of the instance `alias` a `LET` declares when `subs` are applied around its use:
/// its `WITH` expressions, which are apart from the text, read the names around the `LET`, so
/// for a binder of [`owned_name`] that gets another name, it is that of a copy that reads the
/// new one. Any other name in the text of the instance can come from a module around it, and
/// is not the one `subs` replace, unless an earlier renaming of the use gave it. The copy is
/// made at once if the instance is loaded, and otherwise with it ([`load_renamed_instances`]).
fn renamed_instance(alias: &Arc<str>, subs: &[(Arc<str>, Expr)]) -> Arc<str> {
    let scopes = NAMING.with(|cell| match &cell.borrow().binders {
        Binders::Owned(scopes) => Some(scopes.clone()),
        _ => None,
    });
    if let Some(scopes) = scopes {
        scopes.read_by(declared_instance(alias), subs);
    }
    let is_given = |name: &Arc<str>| names_given_to_instance(alias).any(|given| given == &**name);
    let is_run = NAMING.with(|cell| cell.borrow().is_run);
    let renames: Vec<(Arc<str>, Arc<str>)> = subs
        .iter()
        .filter_map(|(from, to)| match to {
            Expr::Var(to) if to != from && (is_owned(from) || is_given(from)) => {
                Some((from.clone(), to.clone()))
            }
            _ => None,
        })
        .filter(|(from, _)| {
            !is_run
                || !crate::eval::is_instance_of_run(alias)
                || crate::eval::instance_reads(alias, from)
        })
        .collect();
    renamed_alias(alias, &renames)
}

/// The alias of the copy of the instance `alias`, itself a copy or not, that reads the second
/// name of each of `renames` where it reads the first.
fn renamed_alias(alias: &Arc<str>, renames: &[(Arc<str>, Arc<str>)]) -> Arc<str> {
    if renames.is_empty() {
        return alias.clone();
    }
    let (base, mut all) = instance_renames(alias);
    let given: Vec<Arc<str>> = all.values().cloned().collect();
    for to in all.values_mut() {
        if let Some((_, new)) = renames.iter().find(|(from, _)| from == to) {
            *to = new.clone();
        }
    }
    for (from, to) in renames {
        if !given.contains(from) {
            all.entry(from.clone()).or_insert_with(|| to.clone());
        }
    }
    all.retain(|from, to| from != to);
    if all.is_empty() {
        return base.into();
    }
    if !all.values().all(|to| is_owned(to)) {
        READS_OTHER_NAMES.store(true, std::sync::atomic::Ordering::Release);
    }
    let written: Vec<String> = all
        .iter()
        .map(|(from, to)| format!("{from} {to}"))
        .collect();
    let copy: Arc<str> = format!("{base}{RENAMED}{}", written.join(",")).into();
    load_renamed_instance(&copy);
    copy
}

/// `instance`, the one that the definitions of an instance with parameters name as `alias`, as
/// the copy that `alias` is of it.
pub(crate) fn with_renames_of(alias: &str, instance: Expr) -> Expr {
    let renames: Vec<(Arc<str>, Arc<str>)> = instance_renames(alias).1.into_iter().collect();
    match instance {
        Expr::Var(base) => Expr::Var(renamed_alias(&base, &renames)),
        Expr::FnCall(base, args) => Expr::FnCall(renamed_alias(&base, &renames), args),
        other => other,
    }
}

/// Whether a copy of a `LET` instance reads a name that is not one of [`owned_name`].
static READS_OTHER_NAMES: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether an instance a `LET` declares that `body` uses can read `name`, one bound around
/// `body`, so that it needs the name and not only its value in `body`.
pub(crate) fn is_read_by_instance(name: &str, body: &Expr) -> bool {
    has_let_instance()
        && (is_owned(name)
            || READS_OTHER_NAMES.load(std::sync::atomic::Ordering::Acquire)
                && uses_let_instance(body))
}

/// `name` without what tells it apart from others written the same.
fn name_as_written(name: &str) -> &str {
    name.split_once('$').map_or(name, |(name, _)| name)
}

/// The names that the use `alias` of a copy of an instance reads instead of others.
pub(crate) fn names_given_to_instance(alias: &str) -> impl Iterator<Item = &str> {
    let renames = alias.split_once(RENAMED).map_or("", |(_, renames)| renames);
    renames
        .split(',')
        .filter_map(|rename| rename.split_once(' ').map(|(_, to)| to))
}

/// The alias `alias` as declared, without what tells a copy apart.
pub(crate) fn instance_without_renames(alias: &str) -> &str {
    alias.split_once(RENAMED).map_or(alias, |(base, _)| base)
}

/// The names `expr` reads, a copy of a `LET` instance also the names it is given.
pub(crate) fn names_read_by(expr: &Expr) -> BTreeSet<Arc<str>> {
    crate::eval::used_names(expr)
        .into_iter()
        .flat_map(|name| {
            let given = names_given_to_instance(&name).map(Arc::from);
            let written = instance_without_renames(&name);
            let written: Arc<str> = written.into();
            given
                .chain([written])
                .chain([name.clone()])
                .collect::<Vec<_>>()
        })
        .collect()
}

/// The alias of the instance a `LET` declares that the path `alias` starts from in the text
/// of its own module: `L` of `L!J`, without what tells a copy apart.
pub(crate) fn declared_instance(alias: &str) -> &str {
    let path = instance_without_renames(alias);
    path.split_once('!').map_or(path, |(declared, _)| declared)
}

/// The alias `alias` as declared, and the names it reads instead of others.
fn instance_renames(alias: &str) -> (&str, BTreeMap<Arc<str>, Arc<str>>) {
    let (base, renames) = alias.split_once(RENAMED).unwrap_or((alias, ""));
    let renames = renames
        .split(',')
        .filter_map(|rename| rename.split_once(' '))
        .map(|(from, to)| (from.into(), to.into()));
    (base, renames.collect())
}

/// Adds to the instances of the run the copies that `expr` uses.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn load_renamed_instances(expr: &Expr) {
    crate::eval::visit_subexpressions(expr, &|part| {
        if let Expr::QualifiedCall(instance, ..) = part
            && let Expr::Var(alias) | Expr::FnCall(alias, _) = instance.as_ref()
            && alias.contains(RENAMED)
        {
            load_renamed_instance(alias);
        }
        false
    });
}

/// Adds the instance `copy`, an alias [`renamed_instance`] gives, to those of the run, if the
/// instance it is a copy of is one.
fn load_renamed_instance(copy: &Arc<str>) {
    let (base, _) = instance_renames(copy);
    crate::eval::copy_let_instance(
        base,
        copy,
        |definitions| renamed_definitions(copy, &[], definitions),
        |instance| renamed_template(copy, instance),
    );
}

/// The definitions of the instance `alias`, one of `resolved` or a copy of one.
pub(crate) fn instance_or_copy<'a>(
    alias: &Arc<str>,
    resolved: impl Fn(&str) -> Option<&'a Definitions>,
) -> Option<Definitions> {
    match alias.split_once(RENAMED) {
        None => resolved(alias).cloned(),
        Some((base, _)) => resolved(base).map(|found| renamed_definitions(alias, &[], found)),
    }
}

/// [`instance_or_copy`] for an instance with parameters.
pub(crate) fn template_or_copy<'a>(
    alias: &Arc<str>,
    templates: impl Fn(&str) -> Option<&'a Arc<crate::eval::ParameterizedInstance>>,
) -> Option<Arc<crate::eval::ParameterizedInstance>> {
    match alias.split_once(RENAMED) {
        None => templates(alias).cloned(),
        Some((base, _)) => templates(base).map(|found| Arc::new(renamed_template(alias, found))),
    }
}

/// `instance`, with parameters, as its copy `copy` reads its names: in its `WITH` expressions
/// too, not under the names they are for, and in the instances its module declares in turn,
/// which its substitutions name.
fn renamed_template(
    copy: &Arc<str>,
    instance: &crate::eval::ParameterizedInstance,
) -> crate::eval::ParameterizedInstance {
    let renames = instance_name_renames(copy, &instance.params);
    let renamed = |(target, with): &(Arc<str>, Expr)| {
        let with = naming_as(COPYING, || match with {
            Expr::Lambda(params, nested) if names_instance(nested) => {
                let nested = substitute_instance(nested, &renames);
                Expr::Lambda(params.clone(), Box::new(nested))
            }
            _ if names_instance(with) => substitute_instance(with, &renames),
            _ => substitute_expr(with, &renames),
        });
        (target.clone(), with)
    };
    crate::eval::ParameterizedInstance {
        params: instance.params.clone(),
        module_defs: renamed_definitions(copy, &instance.params, &instance.module_defs),
        substitutions: instance.substitutions.iter().map(renamed).collect(),
        abstraction: instance.abstraction.clone(),
    }
}

const COPYING: Naming = Naming {
    binders: Binders::Kept,
    is_run: true,
};

/// What the copy `copy` of an instance reads instead of each name, `parameters` apart.
fn instance_name_renames(copy: &str, parameters: &[Arc<str>]) -> Vec<(Arc<str>, Expr)> {
    let (_, renames) = instance_renames(copy);
    renames
        .into_iter()
        .filter(|(from, _)| !parameters.contains(from))
        .map(|(from, to)| (from, Expr::Var(to)))
        .collect()
}

/// The `definitions` of the instance that `copy` is a copy of, as that one reads its names
/// and under its keys.
fn renamed_definitions(
    copy: &Arc<str>,
    parameters: &[Arc<str>],
    definitions: &Definitions,
) -> Definitions {
    let (base, _) = instance_renames(copy);
    let prefix = crate::ast::instance_key(base, "");
    let key = |name: &Arc<str>| match name.strip_prefix(&*prefix) {
        Some(name) => crate::ast::instance_key(copy, name),
        None => name.clone(),
    };
    let mut renames = instance_name_renames(copy, parameters);
    renames.extend(
        definitions
            .keys()
            .filter(|name| name.starts_with(&*prefix))
            .map(|name| (name.clone(), Expr::Var(key(name)))),
    );
    let renamed = naming_as(COPYING, || {
        apply_shared_substitutions(definitions, &renames)
    });
    renamed
        .into_iter()
        .map(|(name, definition)| (key(&name), definition))
        .collect()
}

/// The body `body` of a `LAMBDA` applied to the arguments `subs`. When it uses an instance a
/// `LET` declares, which can read the parameters apart from `body`, each gets a new name that
/// a `LET` around the result binds to its argument.
fn reduced(body: &Expr, subs: &[(Arc<str>, Expr)]) -> Expr {
    let is_read = |(param, _): &(Arc<str>, Expr)| is_read_by_instance(param, body);
    let is_only_bound = |entry: &(Arc<str>, Expr)| is_only_bound(entry, body);
    if !subs
        .iter()
        .any(|entry| is_read(entry) || is_only_bound(entry))
    {
        return substitute_expr(body, subs);
    }
    if NAMING.with(|cell| cell.borrow().is_run) {
        return applied(body, subs);
    }
    let is_bound =
        |entry: &(Arc<str>, Expr)| !matches!(entry.1, Expr::Lambda(..)) || is_read(entry);
    let is_used = |name: &Arc<str>| {
        mentions(body, name)
            || subs
                .iter()
                .any(|(param, argument)| param == name || mentions(argument, name))
    };
    let bound: Vec<(Arc<str>, Arc<str>, &Expr)> = subs
        .iter()
        .filter(|entry| is_bound(entry))
        .map(|(param, argument)| (param.clone(), fresh_name(param, is_used), argument))
        .collect();
    let renames: Vec<(Arc<str>, Expr)> = bound
        .iter()
        .map(|(param, new, _)| (param.clone(), Expr::Var(new.clone())))
        .collect();
    let arguments = subs.iter().filter(|entry| !is_bound(entry)).cloned();
    let arguments: Vec<(Arc<str>, Expr)> = bound
        .iter()
        .filter(|(param, _, argument)| !is_only_bound(&(param.clone(), (*argument).clone())))
        .map(|(_, new, argument)| (new.clone(), (*argument).clone()))
        .chain(arguments)
        .collect();
    let called = substitute_expr(&substitute_expr(body, &renames), &arguments);
    let with_bindings = |called: Expr| {
        bound
            .iter()
            .rev()
            .fold(called, |inner, (_, new, argument)| {
                Expr::Let(
                    new.clone(),
                    Box::new(let_binding(argument)),
                    Box::new(inner),
                )
            })
    };
    match called {
        Expr::Lambda(params, called) => Expr::Lambda(params, Box::new(with_bindings(*called))),
        called => with_bindings(called),
    }
}

/// `with` for the arguments `subs` if it is `I!Op` or `I(e)!Op`, which can stand for an
/// operator with parameters and so gets no `LET`. `I` is declared around the instance that
/// `with` is for, and so reads none of the parameters of that one; `e` can.
fn instance_operator_with(with: &Expr, subs: &[(Arc<str>, Expr)]) -> Option<Expr> {
    let Expr::QualifiedCall(instance, op, args) = with else {
        return None;
    };
    let instance = match instance.as_ref() {
        Expr::Var(_) => instance.as_ref().clone(),
        Expr::FnCall(alias, given) => Expr::FnCall(
            alias.clone(),
            given.iter().map(|e| substitute_expr(e, subs)).collect(),
        ),
        _ => return None,
    };
    args.is_empty()
        .then(|| Expr::QualifiedCall(Box::new(instance), op.clone(), Vec::new()))
}

/// `with`, the `WITH` expression of an instance with parameters, for the arguments `subs`. An
/// instance that `with` declares in turn reads those apart from the text ([`reduced`]). A
/// `with` that stands for an instance is no value and gets no `LET`.
pub(crate) fn with_arguments(with: &Expr, subs: &[(Arc<str>, Expr)]) -> Expr {
    if let Some(operator) = instance_operator_with(with, subs) {
        return operator;
    }
    let reference = match with {
        Expr::Lambda(_, reference) => reference,
        _ => with,
    };
    match uses_let_instance(with) && !names_instance(reference) {
        true => reduced(with, subs),
        false => substitute_expr(with, subs),
    }
}

/// Whether `expr` is an instance a `LET` declares, and not a use of one.
fn names_instance(expr: &Expr) -> bool {
    matches!(expr, Expr::Var(_) | Expr::FnCall(..)) && crate::eval::names_let_instance(expr)
}

/// The operator `params` `body` with the names `scopes` gives its parameters, binders and
/// `LET` operators and with `subs`, while `scopes` notes those its `LET` instances read.
pub(crate) fn owning(
    params: &[Arc<str>],
    body: &Expr,
    subs: &[(Arc<str>, Expr)],
    scopes: &std::rc::Rc<crate::scopes::InstanceScopes>,
) -> (Vec<Arc<str>>, Expr) {
    naming_binders(Binders::Owned(scopes.clone()), || {
        substitute_operator(params, body, subs)
    })
}

/// The operator `params` `body` with the names `separation` gives its parameters, binders
/// and `LET` operators.
pub(crate) fn separated(
    params: &[Arc<str>],
    body: &Expr,
    separation: std::rc::Rc<crate::scopes::Separation>,
) -> (Vec<Arc<str>>, Expr) {
    naming_binders(Binders::Separate(separation), || {
        substitute_operator(params, body, &[])
    })
}

/// `expr` with the names [`with_distinct_binders`] gave put back as they were written,
/// except where a binder of the same name is used inside, `is_defined` holds for the name, an instance has a variable of that name, or a `LET` operator reads it: that operator can be passed to another, whose
/// binders its definition would then be read inside of.
pub(crate) fn with_written_binders(expr: &Expr, is_defined: &dyn Fn(&Arc<str>) -> bool) -> Expr {
    let read_by_operators = std::cell::RefCell::new(std::collections::BTreeSet::new());
    let instance_variables = std::cell::RefCell::new(std::collections::BTreeSet::new());
    crate::eval::refers_through_definitions(expr, &Definitions::new(), &|e| {
        if let Expr::Let(name, binding, _) = e
            && let Some((params, body)) = crate::eval::parameterized_let_op(binding)
        {
            let bound = crate::eval::binder_names(body);
            let mut read = crate::eval::names_in(body);
            read.retain(|name| !params.contains(name) && !bound.contains(name));
            if read.contains(name) {
                read_by_operators.borrow_mut().insert(name.clone());
            }
            read_by_operators.borrow_mut().append(&mut read);
        }
        if let Expr::InstanceEnabled(bindings, _) = e {
            let names = bindings.iter().map(|(name, _)| name.clone());
            instance_variables.borrow_mut().extend(names);
        }
        false
    });
    let read_by_operators = read_by_operators.into_inner();
    let instance_variables = instance_variables.into_inner();
    let written = crate::eval::binder_names(expr)
        .into_iter()
        .filter(|name| !read_by_operators.contains(name))
        .filter_map(|name| {
            let written: Arc<str> = name_without_level(&name).into();
            let is_free = !is_defined(&written) && !instance_variables.contains(&written);
            (written != name && is_free).then_some((name, written))
        })
        .collect();
    let binders = Binders::Written {
        written: std::rc::Rc::new(written),
        around: Vec::new(),
    };
    naming_binders(binders, || substitute_expr(expr, &[]))
}

/// What the names of `LET` operators that are used before they are defined hold, before
/// what tells their `LET` apart. As no other operator has such a name, one an earlier
/// definition uses is known to be the later operator and not one outside the `LET`.
const FORWARD: &str = "$rec";

/// Whether `name` is that of a `LET` operator that is used before it is defined.
pub(crate) fn is_forward(name: &str) -> bool {
    name.contains(FORWARD)
}

/// `name` without what [`naming_forward_uses`] adds.
pub(crate) fn name_without_forward(name: &str) -> &str {
    name.split_once(FORWARD).map_or(name, |(name, _)| name)
}

/// Whether `name` and `other` are operators of one `LET` of which one is used before it is
/// defined.
pub(crate) fn are_defined_together(name: &str, other: &str) -> bool {
    let id = |name: &str| {
        let (_, id) = name.rsplit_once(FORWARD)?;
        Some(name_without_level(id).to_owned())
    };
    id(name).is_some_and(|own| id(other) == Some(own))
}

/// `binding`, of a `LET` name, as an operator: it is evaluated where the name is used, with the
/// names that are defined there and in the state that is read there.
pub(crate) fn evaluated_where_used(binding: Expr) -> Expr {
    let is_defined =
        matches!(binding, Expr::FnDef(..)) || crate::eval::parameterized_let_op(&binding).is_some();
    match is_defined {
        true => binding,
        false => Expr::Let(
            "_params".into(),
            Box::new(Expr::TupleLit(Vec::new())),
            Box::new(binding),
        ),
    }
}

/// Names, each with the expression it is bound to or replaced by.
type Named = Vec<(Arc<str>, Expr)>;

/// The definitions of a `LET` with each one after those it uses, as `uses` tells, and
/// otherwise in the order they are written. A value that uses itself, directly or through
/// others, is an operator: it is evaluated where it is used.
fn after_what_they_use(bindings: Named, uses: &dyn Fn(&Expr, &Arc<str>) -> bool) -> Named {
    let used: Vec<Vec<usize>> = bindings
        .iter()
        .map(|(_, binding)| {
            let is_used = |(index, (name, _)): (usize, &(Arc<str>, Expr))| {
                uses(binding, name).then_some(index)
            };
            bindings.iter().enumerate().filter_map(is_used).collect()
        })
        .collect();
    let reached: Vec<BTreeSet<usize>> = (0..bindings.len())
        .map(|index| {
            let mut reached = BTreeSet::new();
            let mut pending = used[index].clone();
            while let Some(next) = pending.pop() {
                if reached.insert(next) {
                    pending.extend(&used[next]);
                }
            }
            reached
        })
        .collect();
    let mut order: Vec<usize> = Vec::with_capacity(bindings.len());
    for index in 0..bindings.len() {
        let is_before = |other: &usize| !reached[*other].contains(&index);
        let mut group: Vec<usize> = reached[index].iter().copied().filter(is_before).collect();
        group.sort_by_key(|other| (reached[*other].len(), *other));
        group.push(index);
        for next in group {
            if !order.contains(&next) {
                order.push(next);
            }
        }
    }
    let mut bindings: Vec<Option<(Arc<str>, Expr)>> = bindings.into_iter().map(Some).collect();
    order
        .into_iter()
        .filter_map(|index| {
            let (name, binding) = bindings[index].take()?;
            let binding = match reached[index].contains(&index) {
                true => evaluated_where_used(binding),
                false => binding,
            };
            Some((name, binding))
        })
        .collect()
}

/// The definitions and body of a `LET` with a new name for each operator of `recursive` when
/// one is used before it is defined, and what replaces the names; `id` tells the `LET`s of a
/// module apart, and `uses` whether an expression uses a name.
pub(crate) fn naming_forward_uses(
    bindings: Named,
    body: Expr,
    recursive: &[Arc<str>],
    id: usize,
    uses: &dyn Fn(&Expr, &Arc<str>) -> bool,
) -> (Named, Expr, Named) {
    let bindings = match recursive.is_empty() {
        true => bindings,
        false => after_what_they_use(bindings, uses),
    };
    let is_operator = |binding: &Expr| crate::eval::parameterized_let_op(binding).is_some();
    let forward = bindings.iter().enumerate().any(|(index, (_, earlier))| {
        bindings[index + 1..].iter().any(|(name, later)| {
            recursive.contains(name) && is_operator(later) && uses(earlier, name)
        })
    });
    if !forward {
        return (bindings, body, Vec::new());
    }
    let named = |name: &Arc<str>| -> Arc<str> { format!("{name}{FORWARD}{id}").into() };
    let renames: Named = bindings
        .iter()
        .filter(|(name, binding)| recursive.contains(name) && is_operator(binding))
        .map(|(name, _)| (name.clone(), Expr::Var(named(name))))
        .collect();
    let body = substitute_expr(&body, &renames);
    let bindings = bindings
        .into_iter()
        .map(|(name, binding)| {
            let renamed = renames.iter().any(|(old, _)| *old == name);
            let binding = substitute_expr(&binding, &renames);
            (if renamed { named(&name) } else { name }, binding)
        })
        .collect();
    (bindings, body, renames)
}

/// The operators of the `LET`s `expr` starts with that the definition of the first, `name`,
/// can use: itself, and those of its own `LET` when they are used before they are defined.
fn defined_with(name: &Arc<str>, expr: &Expr) -> Vec<Arc<str>> {
    let mut names = vec![name.clone()];
    let Some((_, id)) = name.rsplit_once(FORWARD) else {
        return names;
    };
    let id = name_as_written(id);
    let mut rest = expr;
    while let Expr::Let(other, _, body) = rest {
        let same = |(_, other): (&str, &str)| name_as_written(other) == id;
        if other.rsplit_once(FORWARD).is_some_and(same) {
            if names.contains(other) {
                break;
            }
            names.push(other.clone());
        }
        rest = body;
    }
    names
}

/// `LET name == binding IN body`, `name` an operator with parameters, with `subs` applied.
/// `defined` holds the operators of the enclosing `LET`s whose definitions are still to
/// come, which already have their new names, and those names.
fn substitute_let_operator(
    (name, binding, body): (&Arc<str>, &Expr, &Expr),
    subs: &[(Arc<str>, Expr)],
    defined: &[(Arc<str>, Arc<str>)],
) -> Expr {
    if let Some((_, new)) = defined.iter().find(|(old, _)| old == name) {
        let later: Vec<_> = defined.iter().filter(|(o, _)| o != name).cloned().collect();
        return let_operator((name, binding, body), new, subs, &later);
    }
    let names = defined_with(name, body);
    let visible: Vec<(Arc<str>, Expr)> = subs
        .iter()
        .filter(|(target, _)| !names.contains(target))
        .cloned()
        .collect();
    let new = names_for(&names, &[binding, body]).unwrap_or_else(|| {
        let replaced = |name: &Arc<str>| visible.iter().any(|(_, r)| mentions(r, name));
        names
            .iter()
            .map(|name| match replaced(name) {
                true => fresh_name(name, |candidate| {
                    replaced(candidate)
                        || names.contains(candidate)
                        || visible.iter().any(|(target, _)| target == candidate)
                        || mentions(binding, candidate)
                        || mentions(body, candidate)
                }),
                false => name.clone(),
            })
            .collect()
    });
    let inner = with_names(&visible, &names, &new);
    let later: Vec<_> = names.iter().cloned().zip(new.iter().cloned()).collect();
    with_bound(&names, || {
        inside_binders(&names, &new, || {
            let_operator((name, binding, body), &new[0], &inner, &later[1..])
        })
    })
}

/// `LET new_name == binding IN body`, the operator written as `name`, with `subs` applied
/// to `binding` and `body`; `defined` as in [`substitute_let_operator`].
fn let_operator(
    (name, binding, body): (&Arc<str>, &Expr, &Expr),
    new_name: &Arc<str>,
    subs: &[(Arc<str>, Expr)],
    defined: &[(Arc<str>, Arc<str>)],
) -> Expr {
    let new_binding = match substitute_expr(binding, subs) {
        Expr::Let(params, arguments, operand) if name.as_ref() == PRIMED => {
            let operand = crate::primed_bindings::primed_operand(*operand);
            let operand = with_definitions_around(&operand).unwrap_or(operand);
            Expr::Let(params, arguments, Box::new(operand))
        }
        other => crate::primed_bindings::primed_definition(new_name, body, other),
    };
    let definition = crate::primed_bindings::LetDefinition {
        name,
        binding,
        body,
        new_binding: &new_binding,
    };
    let new_body = crate::primed_bindings::inside_operator(&definition, new_name, || {
        inside_definition(new_name, &new_binding, || {
            substitute_let_body(body, subs, defined)
        })
    });
    Expr::Let(new_name.clone(), Box::new(new_binding), Box::new(new_body))
}

/// `LET name == binding IN body`, `name` a value, copied while names are replaced in what
/// is primed; `body` alone when every use of `name` is.
fn copy_let_value(
    (name, binding, body): (&Arc<str>, &Expr, &Expr),
    subs: &[(Arc<str>, Expr)],
) -> Expr {
    let names = std::slice::from_ref(name);
    let visible: Vec<_> = subs.iter().filter(|(p, _)| p != name).cloned().collect();
    let is_recursive = matches!(binding, Expr::FnDef(..)) && mentions(binding, name);
    let new = match is_recursive {
        true => names_for(names, &[binding, body]),
        false => None,
    };
    let new_binding = match &new {
        Some(new) => {
            let inner = with_names(&visible, names, new);
            inside_binders(names, new, || substitute_expr(binding, &inner))
        }
        None => substitute_expr(binding, subs),
    };
    let new_binding = match &new_binding {
        Expr::FnDef(..) | Expr::Lambda(..) => {
            let new_name = new.as_ref().map_or(name, |new| &new[0]);
            crate::primed_bindings::primed_definition(new_name, body, new_binding)
        }
        _ => new_binding,
    };
    let definition = crate::primed_bindings::LetDefinition {
        name,
        binding,
        body,
        new_binding: &new_binding,
    };
    if matches!(new_binding, Expr::Lambda(..)) {
        let operator = (name.clone(), new_binding.clone());
        let subs: Vec<_> = visible.into_iter().chain([operator]).collect();
        return crate::primed_bindings::inside_operator(&definition, name, || {
            substitute_expr(body, &subs)
        });
    }
    let new = new.and_then(|new| new.into_iter().next());
    let (name, new_body, is_replaced) =
        crate::primed_bindings::inside_value(&definition, new, |new| {
            substitute_expr(
                body,
                &with_names(&visible, names, std::slice::from_ref(new)),
            )
        });
    if is_replaced && !mentions(&new_body, &name) {
        return new_body;
    }
    Expr::Let(name, Box::new(new_binding), Box::new(new_body))
}

/// `body` of a `LET` with `subs` applied; `defined` as in [`substitute_let_operator`].
fn substitute_let_body(
    body: &Expr,
    subs: &[(Arc<str>, Expr)],
    defined: &[(Arc<str>, Arc<str>)],
) -> Expr {
    match body {
        Expr::Let(name, binding, body)
            if !defined.is_empty() && crate::eval::parameterized_let_op(binding).is_some() =>
        {
            stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || {
                substitute_let_operator((name, binding, body), subs, defined)
            })
        }
        _ => substitute_expr(body, subs),
    }
}

/// Substitute into the body of a binder that binds `var`, avoiding capture.
/// `subs` must already exclude any substitution of `var` itself. If `var` occurs
/// free in a replacement, binding it here would capture that occurrence (`{c \in S
/// : c # author}` with `author <- c` would become `c # c`), so `var` is first
/// renamed to a fresh name that clashes with nothing in scope. Returns the
/// (possibly renamed) bound variable and the substituted body.
fn substitute_bound(var: &Arc<str>, body: &Expr, subs: &[(Arc<str>, Expr)]) -> (Arc<str>, Expr) {
    with_bound(std::slice::from_ref(var), || {
        substitute_bound_body(var, body, subs)
    })
}

fn substitute_bound_body(
    var: &Arc<str>,
    body: &Expr,
    subs: &[(Arc<str>, Expr)],
) -> (Arc<str>, Expr) {
    let names = std::slice::from_ref(var);
    if let Some(new) = names_for(names, &[body]) {
        let subs = with_names(subs, names, &new);
        let body = inside_binders(names, &new, || substitute_expr(body, &subs));
        return (new[0].clone(), body);
    }
    if !subs.iter().any(|(_, repl)| mentions(repl, var)) {
        return (var.clone(), substitute_expr(body, subs));
    }
    let fresh = fresh_name(var, |cand| {
        mentions(body, cand) || subs.iter().any(|(p, r)| p == cand || mentions(r, cand))
    });
    let renamed = substitute_expr(body, &[(var.clone(), Expr::Var(fresh.clone()))]);
    (fresh, substitute_expr(&renamed, subs))
}

/// What each definition becomes, by the address of its body, which it holds: an instance has
/// each of its definitions under two names.
pub(crate) type SharedDefinitions =
    std::collections::HashMap<*const Expr, (Arc<Expr>, (Vec<Arc<str>>, Arc<Expr>))>;

pub fn apply_substitutions(module_defs: &Definitions, subs: &[(Arc<str>, Expr)]) -> Definitions {
    module_defs
        .iter()
        .map(|(name, (params, body))| {
            let (params, body) = substitute_operator(params, body, subs);
            (name.clone(), (params, Arc::new(body)))
        })
        .collect()
}

/// [`apply_substitutions`] for definitions that are there under two names, which share what
/// their body becomes.
pub(crate) fn apply_shared_substitutions(
    module_defs: &Definitions,
    subs: &[(Arc<str>, Expr)],
) -> Definitions {
    let mut substituted = SharedDefinitions::new();
    let mut result = BTreeMap::new();
    for (name, (params, body)) in module_defs {
        let (_, definition) = substituted.entry(Arc::as_ptr(body)).or_insert_with(|| {
            let (params, substituted) = substitute_operator(params, body, subs);
            (body.clone(), (params, Arc::new(substituted)))
        });
        result.insert(name.clone(), definition.clone());
    }
    result
}

/// [`apply_substitutions`] or [`apply_shared_substitutions`].
pub type Substitute = fn(&Definitions, &[(Arc<str>, Expr)]) -> Definitions;

/// [`apply_substitutions`] for the definitions of an instance, which `ENABLED`
/// and fairness in them see through `abstraction` when the instance has one, and
/// with the abstract copies of every definition when they hold one.
pub fn apply_instance_substitutions(
    module_defs: &Definitions,
    subs: &[(Arc<str>, Expr)],
    abstraction: Option<&InstanceAbstraction>,
    apply: Substitute,
) -> Definitions {
    let abstraction = abstraction.filter(|abstraction| {
        module_defs
            .values()
            .any(|(_, body)| abstraction.applies_to(body))
    });
    let Some(abstraction) = abstraction else {
        return apply(module_defs, subs);
    };
    let mut result = abstraction.substituting(|| apply(module_defs, subs));
    for (name, (params, body)) in module_defs {
        let (params, body) = abstraction.abstract_operator(params, body, subs);
        result.insert(
            InstanceAbstraction::abstract_key(name),
            (params, Arc::new(body)),
        );
    }
    result
}

/// The operator `params` `body` with `subs` applied, avoiding capture as for a
/// binder: a substitution of a parameter's name does not reach the body, and a
/// parameter whose name a replacement uses is renamed to a fresh name first
/// (`Op(y) == c + y` with `c <- y` becomes `Op(y$0) == y + y$0`).
pub(crate) fn substitute_operator(
    params: &[Arc<str>],
    body: &Expr,
    subs: &[(Arc<str>, Expr)],
) -> (Vec<Arc<str>>, Expr) {
    with_bound(params, || substitute_operator_body(params, body, subs))
}

fn substitute_operator_body(
    params: &[Arc<str>],
    body: &Expr,
    subs: &[(Arc<str>, Expr)],
) -> (Vec<Arc<str>>, Expr) {
    let free = apart_from(subs, params);
    if let Some(new) = names_for(params, &[body]) {
        let subs = with_names(&free, params, &new);
        let body = inside_binders(params, &new, || substitute_expr(body, &subs));
        return (new, body);
    }
    let mut body = std::borrow::Cow::Borrowed(body);
    let mut renamed = Vec::with_capacity(params.len());
    for param in params {
        if !free.iter().any(|(_, repl)| mentions(repl, param)) {
            renamed.push(param.clone());
            continue;
        }
        let fresh = fresh_name(param, |cand| {
            mentions(&body, cand)
                || params.contains(cand)
                || free.iter().any(|(p, r)| p == cand || mentions(r, cand))
        });
        let renames = [(param.clone(), Expr::Var(fresh.clone()))];
        body = std::borrow::Cow::Owned(substitute_expr(&body, &renames));
        renamed.push(fresh);
    }
    (renamed, substitute_expr(&body, &free))
}

/// An instanced module's variables as `ENABLED` and fairness written in the
/// module see them. In TLA+ `ENABLED A` binds the primed variables of `A`
/// before the instance substitutes, so `ENABLED` asks whether some next values
/// of the module's own variables make `A` true, not some next state of the
/// expressions they are mapped to, and a primed argument passed to `A` is bound
/// apart from them. Each variable is given a fresh name, and each definition an
/// abstract copy over the fresh names (under
/// [`InstanceAbstraction::abstract_key`]); while the instance's definitions are
/// substituted, `ENABLED A` becomes [`Expr::InstanceEnabled`] of the abstract
/// `A`. When the `WITH` maps some variable to an expression rather than to a
/// distinct variable, `WF_v(A)` and `SF_v(A)` become their definitions with that
/// `ENABLED`; otherwise they only rename variables, and are kept.
#[derive(Debug, Clone, PartialEq)]
pub struct InstanceAbstraction {
    fresh: Vec<(Arc<str>, Arc<str>)>,
    renames: Vec<(Arc<str>, Expr)>,
    expands_fairness: bool,
    bound: Vec<Arc<str>>,
    used_by_instances: bool,
}

/// `subs` applied to [`Expr::InstanceEnabled`], which binds the names of its
/// `bindings` in `action`: a substitution of one of them does not reach the
/// action, and one that the action uses and whose replacement uses one of them renames it
/// first. The definitions the action uses read these names too, so nothing else renames them.
fn substitute_instance_enabled(
    bindings: &[(Arc<str>, Expr)],
    action: &Expr,
    subs: &[(Arc<str>, Expr)],
) -> Expr {
    let free: Vec<(Arc<str>, Expr)> = subs
        .iter()
        .filter(|(target, _)| !bindings.iter().any(|(name, _)| name == target))
        .cloned()
        .collect();
    let read = names_read_by(action);
    let captured = |name: &Arc<str>| {
        free.iter()
            .any(|(target, repl)| read.contains(target) && mentions(repl, name))
    };
    let mut action = action.clone();
    let mut names = Vec::with_capacity(bindings.len());
    for (name, _) in bindings {
        if !captured(name) {
            names.push(name.clone());
            continue;
        }
        let fresh = fresh_name(name, |cand| {
            mentions(&action, cand)
                || bindings.iter().any(|(other, _)| other == cand)
                || free.iter().any(|(p, r)| p == cand || mentions(r, cand))
        });
        action = substitute_expr(&action, &[(name.clone(), Expr::Var(fresh.clone()))]);
        names.push(fresh);
    }
    let bindings = names
        .into_iter()
        .zip(bindings)
        .map(|(name, (_, value))| (name, substitute_expr(value, subs)))
        .collect();
    let action = without_abstraction(|| substitute_expr(&action, &free));
    Expr::InstanceEnabled(bindings, Box::new(action))
}

/// Whether `expr` is a name or a tuple of names, as the body of `vars == <<x, y>>`.
pub(crate) fn is_variable_tuple(expr: &Expr) -> bool {
    match expr {
        Expr::Var(_) => true,
        Expr::TupleLit(items) => items.iter().all(is_variable_tuple),
        _ => false,
    }
}

/// Which fairness condition [`InstanceAbstraction::fairness`] defines.
#[derive(Clone, Copy)]
enum Fairness {
    Weak,
    Strong,
}

const ABSTRACT_SUFFIX: &str = "$abstract";
const FRESH_SUFFIX: &str = "$";

thread_local! {
    static ABSTRACTION: std::cell::RefCell<Option<InstanceAbstraction>> =
        const { std::cell::RefCell::new(None) };
}

fn abstraction_in_scope() -> Option<InstanceAbstraction> {
    ABSTRACTION.with(|cell| cell.borrow().clone())
}

/// Restores the abstraction in scope before [`with_abstraction_in_scope`] when
/// dropped.
struct RestoreAbstraction(Option<InstanceAbstraction>);

impl Drop for RestoreAbstraction {
    fn drop(&mut self) {
        let previous = self.0.take();
        ABSTRACTION.with(|cell| *cell.borrow_mut() = previous);
    }
}

fn with_abstraction_in_scope<T>(
    abstraction: Option<InstanceAbstraction>,
    body: impl FnOnce() -> T,
) -> T {
    let restore = RestoreAbstraction(ABSTRACTION.with(|cell| cell.replace(abstraction)));
    let result = body();
    drop(restore);
    result
}

/// Whether a substitution made now depends on nothing but the expression and what replaces
/// the names in it.
pub(crate) fn is_context_free() -> bool {
    ABSTRACTION.with(|cell| cell.borrow().is_none())
        && NAMING.with(|cell| matches!(cell.borrow().binders, Binders::Kept))
        && !crate::primed_bindings::is_replacing()
}

fn without_abstraction<T>(body: impl FnOnce() -> T) -> T {
    with_abstraction_in_scope(None, body)
}

/// `body` run with `names` bound around it: the abstraction in scope, if any,
/// leaves them out of the renames it applies under `ENABLED` and fairness, as an
/// operator parameter or quantified name shadows the definition named alike.
fn with_bound<T>(names: &[Arc<str>], body: impl FnOnce() -> T) -> T {
    let outer = ABSTRACTION.with(|cell| {
        cell.borrow_mut().as_mut().map(|abstraction| {
            let outer = abstraction.bound.len();
            abstraction.bound.extend(names.iter().cloned());
            outer
        })
    });
    let result = body();
    if let Some(outer) = outer {
        ABSTRACTION.with(|cell| {
            if let Some(abstraction) = cell.borrow_mut().as_mut() {
                abstraction.bound.truncate(outer);
            }
        });
    }
    result
}

/// A name an instanced module's definitions use for a definition, the key of
/// that definition, and its body when it takes no parameter.
pub type AbstractedDefinition = (Arc<str>, Arc<str>, Option<Arc<Expr>>);

/// Whether `substitutions` keep each of `vars` or map it to a distinct variable of
/// `scope_vars`.
fn maps_to_distinct_variables(
    vars: &[Arc<str>],
    substitutions: &[(Arc<str>, Expr)],
    scope_vars: &[Arc<str>],
) -> bool {
    let targets: Option<std::collections::BTreeSet<&Arc<str>>> = vars
        .iter()
        .map(
            |var| match substitutions.iter().find(|(name, _)| name == var) {
                None => Some(var),
                Some((_, Expr::Var(name))) => Some(name),
                Some(_) => None,
            },
        )
        .map(|target| target.filter(|name| scope_vars.contains(name)))
        .collect();
    targets.is_some_and(|targets| targets.len() == vars.len())
}

/// `renames` with the name of each of `tuples`, definitions whose body is a variable or a tuple
/// of them ([`is_variable_tuple`]), renamed to that body with the other renames applied.
pub(crate) fn with_variable_tuples(
    renames: Vec<(Arc<str>, Expr)>,
    tuples: &[(Arc<str>, Arc<Expr>)],
) -> Vec<(Arc<str>, Expr)> {
    let bodies: BTreeMap<&Arc<str>, &Arc<Expr>> = tuples
        .iter()
        .rev()
        .map(|(name, body)| (name, body))
        .collect();
    let mut renames = renames;
    let expanded: Vec<(usize, &Arc<Expr>)> = renames
        .iter()
        .enumerate()
        .filter_map(|(index, (name, _))| Some((index, *bodies.get(name)?)))
        .collect();
    for _ in 0..=tuples.len() {
        let replaced: Vec<(usize, Expr)> = expanded
            .iter()
            .map(|(index, body)| (*index, substitute_expr(body, &renames)))
            .collect();
        let unchanged = replaced
            .iter()
            .all(|(index, replacement)| renames[*index].1 == *replacement);
        for (index, replacement) in replaced {
            renames[index].1 = replacement;
        }
        if unchanged {
            break;
        }
    }
    renames
}

/// Whether the `WITH` expression of one of `instances` mentions `ENABLED`.
pub(crate) fn substitute_enabled(instances: &[InstanceDecl]) -> bool {
    instances
        .iter()
        .flat_map(|instance| &instance.substitutions)
        .any(|(_, with)| crate::eval::mentions_enabled(with))
}

/// What the names that an [`InstanceAbstraction`] makes are told from others by.
#[derive(Clone, Copy)]
pub enum InstanceNames<'a> {
    /// The alias of a named instance.
    Alias(&'a str),
    /// The `copy` that an unnamed `INSTANCE` makes of `module`. What it copies can hold abstract
    /// copies already, made for another unnamed `INSTANCE` in that module, and these are not the
    /// same. A copy in a module that is not the root can be instanced again with a
    /// substitution for a variable of that module, which must not reach the ones it binds.
    Copy {
        module: &'a str,
        copy: &'a str,
        is_in_root: bool,
    },
}

impl InstanceNames<'_> {
    pub fn abstract_key(self, key: &str) -> Arc<str> {
        match self {
            Self::Alias(_) => InstanceAbstraction::abstract_key(key),
            Self::Copy { copy, .. } => InstanceAbstraction::abstract_key(&format!("{key}~{copy}")),
        }
    }

    fn fresh_variable(self, var: &Arc<str>, scope_vars: &[Arc<str>]) -> Arc<str> {
        match self {
            Self::Alias(alias) => InstanceAbstraction::fresh_variable(alias, var, scope_vars),
            Self::Copy {
                module,
                copy,
                is_in_root,
            } => {
                let kept = if is_in_root { scope_vars } else { &[] };
                InstanceAbstraction::fresh_variable(&format!("{module}#{copy}"), var, kept)
            }
        }
    }
}

impl InstanceAbstraction {
    /// The abstraction of the instance of a module with the variables
    /// `module_vars` and the constants `constants`, instanced with
    /// `substitutions` from a module with the variables `scope_vars`; `None`
    /// when the module has no variable. Fairness is expanded unless each
    /// variable keeps its name or is mapped to a distinct variable of
    /// `scope_vars`. `definitions` gives, for each name the module's
    /// definitions refer to a definition by, the key of that definition and its
    /// body when it takes no parameter; a name the module declares as a variable
    /// or constant names that. A definition whose body is a variable or a tuple of them,
    /// as `vars == <<x, y>>`, is replaced by that body over the fresh
    /// variables, so `UNCHANGED vars` and the subscript `_vars` name variables.
    /// `names` gives the fresh variables and the keys of the abstract copies. `instances` replaces each path
    /// to a named instance the module declares by the path to its abstract
    /// twin, the same instance with the `WITH` expressions over the fresh
    /// variables and the abstract copies.
    pub fn new(
        module_vars: &[Arc<str>],
        constants: &[Arc<str>],
        substitutions: &[(Arc<str>, Expr)],
        scope_vars: &[Arc<str>],
        names: InstanceNames,
        definitions: impl IntoIterator<Item = AbstractedDefinition>,
        instances: Vec<(Arc<str>, Expr)>,
    ) -> Option<Self> {
        if module_vars.is_empty() {
            return None;
        }
        let fresh: Vec<(Arc<str>, Arc<str>)> = module_vars
            .iter()
            .map(|var| (var.clone(), names.fresh_variable(var, scope_vars)))
            .collect();
        let definitions: Vec<AbstractedDefinition> = definitions.into_iter().collect();
        let mut renames: Vec<(Arc<str>, Expr)> = fresh
            .iter()
            .filter(|(var, name)| var != name)
            .map(|(var, name)| (var.clone(), Expr::Var(name.clone())))
            .collect();
        let mut tuples: Vec<(Arc<str>, Arc<Expr>)> = Vec::new();
        for (name, key, body) in &definitions {
            if module_vars.contains(name) || constants.contains(name) {
                continue;
            }
            if let Some(body) = body.as_ref().filter(|body| is_variable_tuple(body)) {
                tuples.push((name.clone(), body.clone()));
            }
            renames.push((name.clone(), Expr::Var(names.abstract_key(key))));
        }
        renames.extend(instances);
        Some(Self {
            fresh,
            renames: with_variable_tuples(renames, &tuples),
            expands_fairness: !maps_to_distinct_variables(module_vars, substitutions, scope_vars),
            bound: Vec::new(),
            used_by_instances: false,
        })
    }

    /// The abstraction [`InstanceAbstraction::new`] makes for the instance, for the
    /// `WITH` expressions of the named instances its module declares, which are
    /// evaluated outside the instance: `renames` give each variable of the module its
    /// fresh name, and reach its abstract copies and twins from there.
    pub fn for_nested_instances(
        module_vars: &[Arc<str>],
        substitutions: &[(Arc<str>, Expr)],
        scope_vars: &[Arc<str>],
        prefix: &str,
        renames: Vec<(Arc<str>, Expr)>,
    ) -> Self {
        Self {
            fresh: module_vars
                .iter()
                .map(|var| (var.clone(), Self::fresh_variable(prefix, var, scope_vars)))
                .collect(),
            renames,
            expands_fairness: !maps_to_distinct_variables(module_vars, substitutions, scope_vars),
            bound: Vec::new(),
            used_by_instances: true,
        }
    }

    /// This abstraction, whose abstract copies are needed whatever the module's
    /// definitions mention when the `WITH` expression of one of `instances`, the ones
    /// the module declares, mentions `ENABLED`.
    pub fn with_instances(self, instances: &[InstanceDecl]) -> Self {
        Self {
            used_by_instances: substitute_enabled(instances),
            ..self
        }
    }

    /// This abstraction for a module nested in others, whose variables include
    /// theirs: `used` are the ones its definitions name, and only these decide
    /// whether fairness is expanded, so `y <- a` renames `y` in a module that sees
    /// `a` and does not use it.
    pub fn with_used_variables(
        self,
        used: &[Arc<str>],
        substitutions: &[(Arc<str>, Expr)],
        scope_vars: &[Arc<str>],
    ) -> Self {
        Self {
            expands_fairness: !maps_to_distinct_variables(used, substitutions, scope_vars),
            ..self
        }
    }

    /// The renames of the module's variables and definitions, without those of
    /// the names bound where they apply.
    fn renames_in_scope(&self) -> Vec<(Arc<str>, Expr)> {
        self.renames
            .iter()
            .filter(|(name, _)| !self.bound.contains(name))
            .cloned()
            .collect()
    }

    /// Whether substituting into `body` meets what this abstraction rewrites: an
    /// `ENABLED`, or a fairness condition when the instance maps its variables
    /// to expressions.
    pub fn applies_to(&self, body: &Expr) -> bool {
        match self.expands_fairness {
            _ if self.used_by_instances => true,
            true => crate::eval::mentions_enabled(body),
            false => crate::eval::contains_enabled(body),
        }
    }

    /// Whether the `WITH` expression of an instance that the module declares mentions
    /// `ENABLED`, so that it needs this abstraction even if no definition does.
    pub fn is_used_by_instances(&self) -> bool {
        self.used_by_instances
    }

    /// The key of the abstract copy of the definition with the key `key`, and
    /// the alias of the abstract twin of the instance with the alias `key`.
    pub fn abstract_key(key: &str) -> Arc<str> {
        Arc::from(format!("{key}{ABSTRACT_SUFFIX}"))
    }

    /// `key` without the suffix [`InstanceAbstraction::abstract_key`] adds.
    pub fn written_key(key: &str) -> &str {
        key.strip_suffix(ABSTRACT_SUFFIX).unwrap_or(key)
    }

    /// Whether `key` is an [`InstanceAbstraction::abstract_key`].
    pub fn is_abstract_key(key: &str) -> bool {
        key.ends_with(ABSTRACT_SUFFIX)
    }

    /// The name `ENABLED` written in the instance with the variables
    /// `scope_vars` around it, whose fresh names start with `prefix`, binds the
    /// module variable `var` by: `var` itself when it names a variable of the
    /// scope, as TLC binds primed variables by name, and a fresh name otherwise.
    pub fn fresh_variable(prefix: &str, var: &Arc<str>, scope_vars: &[Arc<str>]) -> Arc<str> {
        match scope_vars.contains(var) {
            true => var.clone(),
            false => Arc::from(format!("{prefix}!{var}{FRESH_SUFFIX}")),
        }
    }

    /// Whether `name`, with any primes, is a fresh name
    /// [`InstanceAbstraction::fresh_variable`] gives a module variable.
    pub fn is_fresh_variable(name: &str) -> bool {
        name.trim_end_matches('\'')
            .strip_suffix(FRESH_SUFFIX)
            .is_some_and(|base| base.contains('!') && !base.ends_with(ABSTRACT_SUFFIX))
    }

    /// `name`, a variable name with any primes, as written in its module: a
    /// fresh name [`InstanceAbstraction::fresh_variable`] gives is shown as the
    /// module variable it stands for, and one a substitution gives a bound name as
    /// the bound name.
    pub fn written_variable(name: &str) -> std::borrow::Cow<'_, str> {
        let base = name.trim_end_matches('\'');
        let primes = &name[base.len()..];
        match base.strip_suffix(FRESH_SUFFIX) {
            Some(fresh) if Self::is_fresh_variable(base) => {
                let var = fresh.rsplit_once('!').map_or(fresh, |(_, var)| var);
                std::borrow::Cow::Owned(format!("{var}{primes}"))
            }
            _ if !base.contains('!') && base.find('$').is_some_and(|at| at > 0) => {
                std::borrow::Cow::Owned(format!("{}{primes}", crate::ast::written_name(base)))
            }
            _ => std::borrow::Cow::Borrowed(name),
        }
    }

    /// `subs`, written for a named instance the module declares, as its
    /// abstract twin takes them: the module's variables by their fresh names,
    /// its definitions and instances by their abstract copies and twins, and the
    /// rest of `subs` as they are.
    pub fn abstract_substitutions(&self, subs: &[(Arc<str>, Expr)]) -> Vec<(Arc<str>, Expr)> {
        self.fresh
            .iter()
            .map(|(var, fresh)| (var.clone(), Expr::Var(fresh.clone())))
            .chain(self.renames.iter().cloned())
            .chain(self.of_other_names(subs))
            .collect()
    }

    /// `substitute` run with `ENABLED` and fairness rewritten as this abstraction
    /// defines.
    pub fn substituting<T>(&self, substitute: impl FnOnce() -> T) -> T {
        with_abstraction_in_scope(Some(self.clone()), substitute)
    }

    /// [`InstanceAbstraction::substituting`] for an expression in the scope of the
    /// parameters `names`.
    pub fn substituting_under<T>(&self, names: &[Arc<str>], substitute: impl FnOnce() -> T) -> T {
        self.substituting(|| with_bound(names, substitute))
    }

    /// The abstract copy of the operator `params` `body`: over the fresh
    /// variables and the abstract copies of the definitions, with `substitutions`
    /// applied to the rest.
    pub fn abstract_operator(
        &self,
        params: &[Arc<str>],
        body: &Expr,
        substitutions: &[(Arc<str>, Expr)],
    ) -> (Vec<Arc<str>>, Expr) {
        without_abstraction(|| {
            let (params, body) = substitute_operator(params, body, &self.renames);
            substitute_operator(&params, &body, &self.of_other_names(substitutions))
        })
    }

    /// `substitutions` without those of the module's variables, which the
    /// abstract copies keep as variables.
    fn of_other_names(&self, substitutions: &[(Arc<str>, Expr)]) -> Vec<(Arc<str>, Expr)> {
        substitutions
            .iter()
            .filter(|(target, _)| !self.fresh.iter().any(|(var, _)| var == target))
            .cloned()
            .collect()
    }

    fn enabled(&self, action: &Expr, subs: &[(Arc<str>, Expr)]) -> Expr {
        let bindings = self
            .fresh
            .iter()
            .map(|(var, fresh)| {
                (
                    fresh.clone(),
                    substitute_expr(&Expr::Var(var.clone()), subs),
                )
            })
            .collect();
        let action = without_abstraction(|| {
            substitute_expr(
                &substitute_expr(action, &self.renames_in_scope()),
                &self.of_other_names(subs),
            )
        });
        Expr::InstanceEnabled(bindings, Box::new(action))
    }

    /// `WF_v(A)` (`SF_v(A)`) by its definition, `[]<>~ENABLED <<A>>_v \/ []<><<A>>_v`
    /// (`<>[]~ENABLED <<A>>_v \/ []<><<A>>_v`), with this abstraction's `ENABLED`.
    fn fairness(
        &self,
        fairness: Fairness,
        subscript: &Expr,
        action: &Expr,
        subs: &[(Arc<str>, Expr)],
    ) -> Expr {
        let step = Expr::DiamondAction(
            Box::new(substitute_expr(action, subs)),
            Box::new(substitute_expr(subscript, subs)),
        );
        let written = Expr::DiamondAction(Box::new(action.clone()), Box::new(subscript.clone()));
        let disabled = Expr::Not(Box::new(self.enabled(&written, subs)));
        let often = |f: Expr| Expr::Always(Box::new(Expr::Eventually(Box::new(f))));
        let unless_taken = match fairness {
            Fairness::Weak => often(disabled),
            Fairness::Strong => Expr::Eventually(Box::new(Expr::Always(Box::new(disabled)))),
        };
        Expr::Or(Box::new(unless_taken), Box::new(often(step)))
    }
}

/// The name [`primed_application`] binds its operator to.
pub(crate) const PRIMED: &str = "$primed";

/// How `name'` is shown in a message, where `name` is defined by `body`: the
/// operator call [`primed_application`] binds to its internal name, or `name`.
pub(crate) struct PrimedName<'a> {
    pub name: &'a str,
    pub body: &'a Expr,
}

impl std::fmt::Display for PrimedName<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let call = match self.body {
            Expr::Let(_, _, call) => call,
            other => other,
        };
        let arguments = |args: &[Expr]| match args {
            [] => String::new(),
            args => format!(
                "({})",
                args.iter()
                    .map(crate::eval::format_expr_brief)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        };
        let instance = |instance: &Expr| match instance {
            Expr::Var(alias) => crate::ast::instance_display(alias),
            Expr::FnCall(alias, args) => {
                format!("{}{}", crate::ast::instance_display(alias), arguments(args))
            }
            other => crate::eval::format_expr_brief(other),
        };
        match call {
            Expr::QualifiedCall(alias, op, args) if self.name == PRIMED => {
                write!(f, "{}!{op}{}", instance(alias), arguments(args))
            }
            Expr::FnCall(op, args) if self.name == PRIMED => {
                write!(f, "{}{}", crate::ast::written_name(op), arguments(args))
            }
            Expr::CustomOp(..) if self.name == PRIMED => {
                write!(f, "({})", crate::eval::format_expr_brief(call))
            }
            _ => f.write_str(&InstanceAbstraction::written_variable(self.name)),
        }
    }
}

/// `Op(args)'` (or `I!Op(args)'`) as `LET $primed == Op(args) IN $primed'`: priming an operator with
/// no parameters evaluates its body in the next state, the arguments and every
/// state variable the operator reads included. `$` cannot appear in an identifier,
/// so the name shadows nothing a spec defines.
pub(crate) fn primed_application(call: &Expr) -> Expr {
    let name: Arc<str> = Arc::from(PRIMED);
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

/// Distribute a prime over an expression: `(x >= 0)'` becomes `x' >= 0`.
/// Every state-variable leaf is primed; `constants` and quantifier/`LET`-bound
/// names are left rigid. Zero-arg operators are already inlined at their use
/// sites, so `NonNegative'` reaches here as its body and primes correctly. A
/// call left uninlined (to a `RECURSIVE` operator or an `INSTANCE`'s operator,
/// say) is evaluated whole in the next state: priming its arguments alone would
/// leave its body reading the current one. An operator defined by a `LET` inside
/// the primed expression has its body primed here, so a call of it primes only
/// its arguments. A `LET` whose name or parameter is read by a part evaluated
/// whole in the next state is itself evaluated whole there: its definition is
/// primed here, so that part would prime it a second time
/// (`(LET z == x IN I!Eq(z))'` is `I!Eq(x)` in the next state, not `I!Eq(x')`). So is
/// a `LET` around a use of an instance that a `LET` declares, whose `WITH` can read it.
pub(crate) fn prime_distribute(expr: &Expr, constants: &[Arc<str>]) -> Expr {
    PrimeDistribution { constants }.distribute(expr, &mut Vec::new())
}

/// `LAMBDA e : Op(e)` for the operator name `Op`, with a parameter for each of `elements`,
/// and any other expression as it is: a prime over the application goes into a `LAMBDA`,
/// but not into a name.
pub(crate) fn applied_to(operator: &Expr, elements: &[&str]) -> Expr {
    let params: Vec<Arc<str>> = elements.iter().map(|&element| element.into()).collect();
    let arguments = params.iter().cloned().map(Expr::Var).collect();
    match crate::eval::operator_call(operator, arguments) {
        Some(call) => Expr::Lambda(params, Box::new(call)),
        None => operator.clone(),
    }
}

/// The names [`prime_distribute`] leaves rigid besides the bound ones.
struct PrimeDistribution<'a> {
    constants: &'a [Arc<str>],
}

impl PrimeDistribution<'_> {
    fn distribute(&self, expr: &Expr, bound: &mut Vec<Arc<str>>) -> Expr {
        use Expr::*;
        let un = |e: &Expr, b: &mut Vec<Arc<str>>| Box::new(self.distribute(e, b));
        let binder = |s: &Self, n: &Arc<str>, dom: &Expr, body: &Expr, b: &mut Vec<Arc<str>>| {
            let d = Box::new(s.distribute(dom, b));
            b.push(n.clone());
            let body = Box::new(s.distribute(body, b));
            b.pop();
            (d, body)
        };
        match expr {
            Var(v) => {
                if bound.iter().any(|x| x == v)
                    || self.constants.iter().any(|c| c == v)
                    || crate::ast::is_old_value_name(v)
                {
                    Var(v.clone())
                } else {
                    Prime(v.clone())
                }
            }
            Prime(v) => Prime(v.clone()),
            Lit(x) => Lit(x.clone()),
            OldValue => OldValue,
            Unbounded(quantifier, name) => Unbounded(*quantifier, name.clone()),
            Unparsed(unparsed) => Unparsed(unparsed.clone()),
            JavaTime => JavaTime,
            SystemTime => SystemTime,
            Any => Any,
            EmptyBag => EmptyBag,
            Unchanged(vs) => Unchanged(vs.clone()),

            Not(e) => Not(un(e, bound)),
            Neg(e) => Neg(un(e, bound)),
            TransitiveClosure(e) => TransitiveClosure(un(e, bound)),
            ReflexiveTransitiveClosure(e) => ReflexiveTransitiveClosure(un(e, bound)),
            Powerset(e) => Powerset(un(e, bound)),
            Cardinality(e) => Cardinality(un(e, bound)),
            IsFiniteSet(e) => IsFiniteSet(un(e, bound)),
            BigUnion(e) => BigUnion(un(e, bound)),
            Domain(e) => Domain(un(e, bound)),
            Len(e) => Len(un(e, bound)),
            Head(e) => Head(un(e, bound)),
            Tail(e) => Tail(un(e, bound)),
            SeqSet(e) => SeqSet(un(e, bound)),
            PrintT(e) => PrintT(un(e, bound)),
            Permutations(e) => Permutations(un(e, bound)),
            TLCToString(e) => TLCToString(un(e, bound)),
            RandomElement(e) => RandomElement(un(e, bound)),
            TLCGet(e) if matches!(e.as_ref(), Lit(crate::ast::Value::Str(key)) if key.as_ref() == "level") => {
                Add(
                    Box::new(expr.clone()),
                    Box::new(Lit(crate::ast::Value::Int(1))),
                )
            }
            TLCGet(e) if matches!(e.as_ref(), Lit(_)) => TLCGet(un(e, bound)),
            TLCGet(e) => {
                let key = un(e, bound);
                let text = |text: &str| Lit(crate::ast::Value::Str(text.into()));
                let is_level = Eq(
                    Box::new(TLCToString(key.clone())),
                    Box::new(text("\"level\"")),
                );
                let next_level = Add(
                    Box::new(TLCGet(Box::new(text("level")))),
                    Box::new(Lit(crate::ast::Value::Int(1))),
                );
                If(
                    Box::new(is_level),
                    Box::new(next_level),
                    Box::new(TLCGet(key)),
                )
            }
            TLCExt(operator, args) => TLCExt(
                *operator,
                args.iter().map(|arg| self.distribute(arg, bound)).collect(),
            ),
            Community(operator, args) => Community(
                *operator,
                args.iter().map(|arg| self.distribute(arg, bound)).collect(),
            ),
            TLCEval(e) => TLCEval(un(e, bound)),
            IsABag(e) => IsABag(un(e, bound)),
            BagToSet(e) => BagToSet(un(e, bound)),
            SetToBag(e) => SetToBag(un(e, bound)),
            BagUnion(e) => BagUnion(un(e, bound)),
            SubBag(e) => SubBag(un(e, bound)),
            BagCardinality(e) => BagCardinality(un(e, bound)),
            Always(e) => Always(un(e, bound)),
            Eventually(e) => Eventually(un(e, bound)),
            EnabledOp(_) | InstanceEnabled(..) => primed_application(expr),

            And(l, r) => And(un(l, bound), un(r, bound)),
            Or(l, r) => Or(un(l, bound), un(r, bound)),
            Implies(l, r) => Implies(un(l, bound), un(r, bound)),
            Equiv(l, r) => Equiv(un(l, bound), un(r, bound)),
            Eq(l, r) => Eq(un(l, bound), un(r, bound)),
            Neq(l, r) => Neq(un(l, bound), un(r, bound)),
            In(l, r) => In(un(l, bound), un(r, bound)),
            NotIn(l, r) => NotIn(un(l, bound), un(r, bound)),
            Add(l, r) => Add(un(l, bound), un(r, bound)),
            Sub(l, r) => Sub(un(l, bound), un(r, bound)),
            Mul(l, r) => Mul(un(l, bound), un(r, bound)),
            Div(l, r) => Div(un(l, bound), un(r, bound)),
            Mod(l, r) => Mod(un(l, bound), un(r, bound)),
            Exp(l, r) => Exp(un(l, bound), un(r, bound)),
            BitwiseAnd(l, r) => BitwiseAnd(un(l, bound), un(r, bound)),
            ActionCompose(l, r) => ActionCompose(un(l, bound), un(r, bound)),
            Lt(l, r) => Lt(un(l, bound), un(r, bound)),
            Le(l, r) => Le(un(l, bound), un(r, bound)),
            Gt(l, r) => Gt(un(l, bound), un(r, bound)),
            Ge(l, r) => Ge(un(l, bound), un(r, bound)),
            SetRange(l, r) => SetRange(un(l, bound), un(r, bound)),
            Union(l, r) => Union(un(l, bound), un(r, bound)),
            Intersect(l, r) => Intersect(un(l, bound), un(r, bound)),
            SetMinus(l, r) => SetMinus(un(l, bound), un(r, bound)),
            Subset(l, r) => Subset(un(l, bound), un(r, bound)),
            FnApp(l, r) => FnApp(un(l, bound), un(r, bound)),
            FnMerge(l, r) => FnMerge(un(l, bound), un(r, bound)),
            SingleFn(l, r) => SingleFn(un(l, bound), un(r, bound)),
            FunctionSet(l, r) => FunctionSet(un(l, bound), un(r, bound)),
            Append(l, r) => Append(un(l, bound), un(r, bound)),
            Concat(l, r) => Concat(un(l, bound), un(r, bound)),
            SelectSeq(l, r) => SelectSeq(un(l, bound), un(&applied_to(r, &[ELEMENT]), bound)),
            Print(l, r) => Print(un(l, bound), un(r, bound)),
            Assert(l, r) => Assert(un(l, bound), un(r, bound)),
            TLCSet(l, r) => TLCSet(un(l, bound), un(r, bound)),
            SortSeq(l, r) => SortSeq(
                un(l, bound),
                un(&applied_to(r, &[ELEMENT, SECOND_ELEMENT]), bound),
            ),
            BagIn(l, r) => BagIn(un(l, bound), un(r, bound)),
            BagAdd(l, r) => BagAdd(un(l, bound), un(r, bound)),
            BagSub(l, r) => BagSub(un(l, bound), un(r, bound)),
            SqSubseteq(l, r) => SqSubseteq(un(l, bound), un(r, bound)),
            BagOfAll(l, r) => BagOfAll(un(l, bound), un(r, bound)),
            CopiesIn(l, r) => CopiesIn(un(l, bound), un(r, bound)),
            LeadsTo(l, r) => LeadsTo(un(l, bound), un(r, bound)),

            If(c, t, e) => If(un(c, bound), un(t, bound), un(e, bound)),
            SubSeq(a, b, c) => SubSeq(un(a, bound), un(b, bound), un(c, bound)),

            Exists(n, d, b) => {
                let (d, b) = binder(self, n, d, b, bound);
                Exists(n.clone(), d, b)
            }
            Forall(n, d, b) => {
                let (d, b) = binder(self, n, d, b, bound);
                Forall(n.clone(), d, b)
            }
            Choose(n, d, b) => {
                let (d, b) = binder(self, n, d, b, bound);
                Choose(n.clone(), d, b)
            }
            FnDef(n, d, b) => {
                let (d, b) = binder(self, n, d, b, bound);
                FnDef(n.clone(), d, b)
            }
            SetFilter(n, d, b) => {
                let (d, b) = binder(self, n, d, b, bound);
                SetFilter(n.clone(), d, b)
            }
            SetMap(n, d, b) => {
                let (d, b) = binder(self, n, d, b, bound);
                SetMap(n.clone(), d, b)
            }
            CustomOp(n, l, r) if bound.contains(n) => {
                CustomOp(n.clone(), un(l, bound), un(r, bound))
            }
            CustomOp(..) => primed_application(expr),
            ChooseUnbounded(n, b) => {
                bound.push(n.clone());
                let body = Box::new(self.distribute(b, bound));
                bound.pop();
                ChooseUnbounded(n.clone(), body)
            }
            Lambda(params, b) => {
                for p in params {
                    bound.push(p.clone());
                }
                let body = Box::new(self.distribute(b, bound));
                for _ in params {
                    bound.pop();
                }
                Lambda(params.clone(), body)
            }
            Let(_, _, body)
                if crate::eval::contains_enabled(body)
                    || crate::eval::visit_subexpressions(
                        body,
                        &crate::eval::names_let_instance,
                    ) =>
            {
                primed_application(expr)
            }
            Let(n, binding, body) => {
                let outer = bound.len();
                let mut names = vec![n.clone()];
                let binding = match (crate::eval::parameterized_let_op(binding), binding.as_ref()) {
                    (Some((params, op_body)), _) => {
                        names = defined_with(n, body);
                        bound.extend(names.iter().cloned());
                        names.extend(params.iter().cloned());
                        bound.extend(params.iter().cloned());
                        let op_body = self.distribute(op_body, bound);
                        Box::new(Let(
                            Arc::from("_params"),
                            Box::new(TupleLit(params.into_iter().map(Var).collect())),
                            Box::new(op_body),
                        ))
                    }
                    (None, FnDef(..)) => {
                        bound.push(n.clone());
                        un(binding, bound)
                    }
                    (None, _) => un(binding, bound),
                };
                bound.truncate(outer);
                bound.push(n.clone());
                let body = Box::new(self.distribute(body, bound));
                bound.pop();
                if reads_in_next_state(&binding, &names) || reads_in_next_state(&body, &names) {
                    return primed_application(expr);
                }
                Let(n.clone(), binding, body)
            }

            SetEnum(elems) => SetEnum(elems.iter().map(|e| self.distribute(e, bound)).collect()),
            TupleLit(elems) => TupleLit(elems.iter().map(|e| self.distribute(e, bound)).collect()),
            Cartesian(sets) => Cartesian(sets.iter().map(|e| self.distribute(e, bound)).collect()),
            RecordLit(fields) => RecordLit(
                fields
                    .iter()
                    .map(|(k, e)| (k.clone(), self.distribute(e, bound)))
                    .collect(),
            ),
            RecordSet(fields) => RecordSet(
                fields
                    .iter()
                    .map(|(k, e)| (k.clone(), self.distribute(e, bound)))
                    .collect(),
            ),
            RecordAccess(e, f) => RecordAccess(un(e, bound), f.clone()),
            TupleAccess(e, i) => TupleAccess(un(e, bound), *i),
            MatchesTuple(e, pattern, unmatched, later) => MatchesTuple(
                un(e, bound),
                pattern.clone(),
                *unmatched,
                later
                    .iter()
                    .map(|e| Arc::new(self.distribute(e, bound)))
                    .collect(),
            ),
            Except(base, updates) => Except(
                un(base, bound),
                updates
                    .iter()
                    .map(|(path, val)| {
                        (
                            path.iter().map(|p| self.distribute(p, bound)).collect(),
                            self.distribute(val, bound),
                        )
                    })
                    .collect(),
            ),
            FnCall(name, args) if bound.contains(name) => FnCall(
                name.clone(),
                args.iter().map(|arg| self.distribute(arg, bound)).collect(),
            ),
            FnCall(_, _) => primed_application(expr),
            QualifiedCall(_, _, _) => primed_application(expr),
            Case(branches) => Case(
                branches
                    .iter()
                    .map(|(c, r)| (self.distribute(c, bound), self.distribute(r, bound)))
                    .collect(),
            ),
            LabeledAction(n, a) => LabeledAction(n.clone(), un(a, bound)),
            ReplacedConstant(n, e) => ReplacedConstant(n.clone(), un(e, bound)),
            RandomConstant(n, instance, e) => {
                RandomConstant(n.clone(), instance.clone(), un(e, bound))
            }
            WeakFairness(v, e) => WeakFairness(un(v, bound), un(e, bound)),
            StrongFairness(v, e) => StrongFairness(un(v, bound), un(e, bound)),
            BoxAction(e, v) => BoxAction(un(e, bound), un(v, bound)),
            DiamondAction(e, v) => DiamondAction(un(e, bound), un(v, bound)),
        }
    }
}

/// The operator a [`primed_application`] evaluates whole in the next state,
/// when `expr` is one.
fn primed_operand(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Let(name, operator, body)
            if name.as_ref() == PRIMED
                && matches!(body.as_ref(), Expr::Prime(primed) if primed.as_ref() == PRIMED) =>
        {
            Some(operator)
        }
        _ => None,
    }
}

/// The call a [`primed_application`] evaluates whole in the next state, when
/// `expr` is one: `I!Op` for `I!Op'`.
pub(crate) fn primed_call(expr: &Expr) -> Option<&Expr> {
    match primed_operand(expr)? {
        Expr::Let(params, arguments, call)
            if params.as_ref() == "_params"
                && matches!(arguments.as_ref(), Expr::TupleLit(elements) if elements.is_empty()) =>
        {
            Some(call)
        }
        _ => None,
    }
}

/// Whether a part of `expr` that a [`primed_application`] evaluates whole in the
/// next state reads one of `names`.
fn reads_in_next_state(expr: &Expr, names: &[Arc<str>]) -> bool {
    crate::eval::refers_through_definitions(expr, &Definitions::new(), &|node| {
        primed_operand(node)
            .is_some_and(|operator| names.iter().any(|name| mentions(operator, name)))
    })
}

/// `UNCHANGED vars` with `subs` applied, split per component in order as TLC
/// splits it: a name replaced by a tuple contributes each of its components,
/// nested tuples flattened; a component that is a name stays in the
/// `UNCHANGED`, and any other expression `e` (a record or function included)
/// becomes `e' = e`.
fn substitute_unchanged(vars: &[Arc<str>], subs: &[(Arc<str>, Expr)]) -> Expr {
    let mut conjuncts = Vec::new();
    for name in vars {
        match subs.iter().find(|(param, _)| param == name) {
            Some((_, replacement)) => push_unchanged_component(replacement, &mut conjuncts),
            None => push_unchanged_name(name.clone(), &mut conjuncts),
        }
    }
    conjuncts
        .into_iter()
        .reduce(|left, right| Expr::And(Box::new(left), Box::new(right)))
        .unwrap_or_else(|| Expr::Unchanged(Vec::new()))
}

fn push_unchanged_component(expr: &Expr, conjuncts: &mut Vec<Expr>) {
    match expr {
        Expr::Var(name) => push_unchanged_name(name.clone(), conjuncts),
        Expr::TupleLit(elements) => {
            for element in elements {
                push_unchanged_component(element, conjuncts);
            }
        }
        other => conjuncts.push(Expr::Eq(
            Box::new(prime_distribute(other, &[])),
            Box::new(other.clone()),
        )),
    }
}

fn push_unchanged_name(name: Arc<str>, conjuncts: &mut Vec<Expr>) {
    match conjuncts.last_mut() {
        Some(Expr::Unchanged(names)) => names.push(name),
        _ => conjuncts.push(Expr::Unchanged(vec![name])),
    }
}

pub fn substitute_expr(expr: &Expr, subs: &[(Arc<str>, Expr)]) -> Expr {
    stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || substitute_node(expr, subs))
}

/// The argument at `index` of a call of `operator` with `subs` applied, and what
/// [`crate::primed_bindings`] puts for the names in it when the operator primes it.
fn substitute_argument(
    operator: &Arc<str>,
    index: usize,
    argument: &Expr,
    subs: &[(Arc<str>, Expr)],
) -> Expr {
    crate::primed_bindings::primed_argument(operator, index, substitute_expr(argument, subs))
}

/// `instance`, the `I` or `P(args)` of `I!Op`, with `subs`. A copy of a `LET` instance
/// ([`renamed_instance`]) follows the instance it is a copy of.
fn substitute_instance(instance: &Expr, subs: &[(Arc<str>, Expr)]) -> Expr {
    let alias = match instance {
        Expr::Var(alias) | Expr::FnCall(alias, _) if names_instance(instance) => alias,
        _ => return replaced_instance(instance, subs),
    };
    let alias = renamed_instance(alias, subs);
    let base = instance_without_renames(&alias);
    let declared = match instance {
        Expr::FnCall(_, args) => Expr::FnCall(base.into(), args.clone()),
        _ => Expr::Var(base.into()),
    };
    with_renames_of(&alias, replaced_instance(&declared, subs))
}

/// `instance`, the `I` or `P(args)` of `I!Op`, with `subs`. A `LAMBDA` for `P` stands for an
/// instance, which is no value, so its arguments are put in place and not bound by a `LET`.
fn replaced_instance(instance: &Expr, subs: &[(Arc<str>, Expr)]) -> Expr {
    if let Expr::FnCall(alias, args) = instance
        && let Some((_, Expr::Lambda(params, reference))) =
            subs.iter().find(|(name, _)| name == alias)
        && params.len() == args.len()
    {
        let args = args.iter().map(|arg| substitute_expr(arg, subs));
        let args: Vec<(Arc<str>, Expr)> = params.iter().cloned().zip(args).collect();
        return substitute_expr(reference, &args);
    }
    substitute_expr(instance, subs)
}

fn substitute_node(expr: &Expr, subs: &[(Arc<str>, Expr)]) -> Expr {
    #[cfg(test)]
    crate::work::count(crate::work::Work::Substitution);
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
            let filtered_subs = apart_from(subs, std::slice::from_ref(var));
            let (nvar, npred) = substitute_bound(var, pred, &filtered_subs);
            Expr::SetFilter(
                nvar,
                Box::new(substitute_expr(domain, subs)),
                Box::new(npred),
            )
        }
        Expr::SetMap(var, domain, body) => {
            let filtered_subs = apart_from(subs, std::slice::from_ref(var));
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
        Expr::Powerset(e) => Expr::Powerset(Box::new(substitute_expr(e, subs))),
        Expr::Cardinality(e) => Expr::Cardinality(Box::new(substitute_expr(e, subs))),
        Expr::IsFiniteSet(e) => Expr::IsFiniteSet(Box::new(substitute_expr(e, subs))),
        Expr::BigUnion(e) => Expr::BigUnion(Box::new(substitute_expr(e, subs))),

        Expr::Exists(var, domain, body) => {
            let filtered_subs = apart_from(subs, std::slice::from_ref(var));
            let (nvar, nbody) = substitute_bound(var, body, &filtered_subs);
            Expr::Exists(
                nvar,
                Box::new(substitute_expr(domain, subs)),
                Box::new(nbody),
            )
        }
        Expr::Forall(var, domain, body) => {
            let filtered_subs = apart_from(subs, std::slice::from_ref(var));
            let (nvar, nbody) = substitute_bound(var, body, &filtered_subs);
            Expr::Forall(
                nvar,
                Box::new(substitute_expr(domain, subs)),
                Box::new(nbody),
            )
        }
        Expr::Choose(var, domain, body) => {
            let filtered_subs = apart_from(subs, std::slice::from_ref(var));
            let (nvar, nbody) = substitute_bound(var, body, &filtered_subs);
            Expr::Choose(
                nvar,
                Box::new(substitute_expr(domain, subs)),
                Box::new(nbody),
            )
        }
        Expr::ChooseUnbounded(var, body) => {
            let filtered_subs = apart_from(subs, std::slice::from_ref(var));
            let (nvar, nbody) = substitute_bound(var, body, &filtered_subs);
            Expr::ChooseUnbounded(nvar, Box::new(nbody))
        }

        Expr::FnApp(f, arg) => Expr::FnApp(
            Box::new(substitute_expr(f, subs)),
            Box::new(substitute_expr(arg, subs)),
        ),
        Expr::FnDef(var, domain, body) => {
            let filtered_subs = apart_from(subs, std::slice::from_ref(var));
            let (nvar, nbody) = substitute_bound(var, body, &filtered_subs);
            Expr::FnDef(
                nvar,
                Box::new(substitute_expr(domain, subs)),
                Box::new(nbody),
            )
        }
        Expr::FnCall(name, args) => {
            let args: Vec<Expr> = args
                .iter()
                .enumerate()
                .map(|(index, arg)| substitute_argument(name, index, arg, subs))
                .collect();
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
                    crate::primed_bindings::suspended(|| reduced(body, &bindings))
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
            if let Some(new) = names_for(params, &[body]) {
                let subs = with_names(&filtered_subs, params, &new);
                let body = inside_binders(params, &new, || substitute_expr(body, &subs));
                return Expr::Lambda(new, Box::new(body));
            }
            let mut renames: Vec<(Arc<str>, Expr)> = Vec::new();
            let mut new_params: Vec<Arc<str>> = Vec::with_capacity(params.len());
            for prm in params {
                if filtered_subs.iter().any(|(_, r)| mentions(r, prm)) {
                    let fresh = fresh_name(prm, |cand| {
                        mentions(body, cand)
                            || new_params.contains(cand)
                            || filtered_subs
                                .iter()
                                .any(|(p, r)| p == cand || mentions(r, cand))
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
            let body = with_bound(params, || substitute_expr(&renamed, &filtered_subs));
            Expr::Lambda(new_params, Box::new(body))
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
            let l = substitute_argument(name, 0, l, subs);
            let r = substitute_argument(name, 1, r, subs);
            match subs.iter().find(|(param, _)| param == name).map(|(_, r)| r) {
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
                    crate::primed_bindings::suspended(|| reduced(body, &bindings))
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
        Expr::MatchesTuple(value, pattern, unmatched, later) => Expr::MatchesTuple(
            Box::new(substitute_expr(value, subs)),
            pattern.clone(),
            *unmatched,
            later
                .iter()
                .map(|e| Arc::new(substitute_expr(e, subs)))
                .collect(),
        ),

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
            let (params, body) = crate::primed_bindings::inside_parameters(&params, || {
                substitute_operator(&params, body, subs)
            });
            Expr::Let(
                Arc::from("_params"),
                Box::new(Expr::TupleLit(params.into_iter().map(Expr::Var).collect())),
                Box::new(body),
            )
        }
        Expr::Let(var, binding, body) => {
            if crate::eval::parameterized_let_op(binding).is_some() {
                return substitute_let_operator((var, binding, body), subs, &[]);
            }
            if crate::primed_bindings::is_replacing() {
                return copy_let_value((var, binding, body), subs);
            }
            if is_defining_in_next_state() {
                let binding = substitute_expr(binding, subs);
                let body = inside_definition(var, &binding, || substitute_expr(body, subs));
                return Expr::Let(var.clone(), Box::new(binding), Box::new(body));
            }
            let filtered_subs = apart_from(subs, std::slice::from_ref(var));
            if matches!(**binding, Expr::FnDef(..)) {
                let inside = Expr::TupleLit(vec![(**binding).clone(), (**body).clone()]);
                if let (nvar, Expr::TupleLit(parts)) =
                    substitute_bound(var, &inside, &filtered_subs)
                    && let [nbinding, nbody] = parts.as_slice()
                {
                    return Expr::Let(nvar, Box::new(nbinding.clone()), Box::new(nbody.clone()));
                }
            }
            let binding = substitute_expr(binding, subs);
            if matches!(binding, Expr::Lambda(_, _))
                && is_read_by_instance(var, body)
                && uses_let_instance(body)
            {
                let (nvar, nbody) = substitute_bound(var, body, &filtered_subs);
                if !mentions(&binding, &nvar) {
                    return Expr::Let(nvar, Box::new(let_binding(&binding)), Box::new(nbody));
                }
            }
            if matches!(binding, Expr::Lambda(_, _)) {
                let mut with_operator = filtered_subs.into_owned();
                with_operator.push((var.clone(), binding));
                return with_bound(std::slice::from_ref(var), || {
                    substitute_expr(body, &with_operator)
                });
            }
            let (nvar, nbody) = substitute_bound(var, body, &filtered_subs);
            if matches!(binding, Expr::FnDef(..)) && mentions(&binding, &nvar) {
                let fresh = fresh_name(&nvar, |candidate| {
                    mentions(&binding, candidate) || mentions(&nbody, candidate)
                });
                let nbody = substitute_expr(&nbody, &[(nvar, Expr::Var(fresh.clone()))]);
                return Expr::Let(fresh, Box::new(binding), Box::new(nbody));
            }
            Expr::Let(nvar, Box::new(binding), Box::new(nbody))
        }
        Expr::Case(branches) => Expr::Case(
            branches
                .iter()
                .map(|(cond, result)| (substitute_expr(cond, subs), substitute_expr(result, subs)))
                .collect(),
        ),

        Expr::Unchanged(vars) if crate::primed_bindings::is_replacing() => {
            let values: Vec<_> = vars
                .iter()
                .filter_map(|name| {
                    let new_name = match subs.iter().find(|(old, _)| old == name) {
                        Some((_, Expr::Var(new))) => new,
                        _ => name,
                    };
                    Some((
                        name.clone(),
                        crate::primed_bindings::primed_value(new_name)?,
                    ))
                })
                .chain(subs.iter().cloned())
                .collect();
            substitute_unchanged(vars, &values)
        }
        Expr::Unchanged(vars) => substitute_unchanged(vars, subs),
        Expr::Prime(var) => {
            let replacement = subs.iter().find(|(param, _)| param == var).map(|(_, r)| r);
            let name = match replacement {
                Some(Expr::Var(name)) => name,
                Some(other) => return prime_distribute(other, &[]),
                None => var,
            };
            if is_defined_around(name)
                && let Some(operand) = with_definitions_around(&Expr::Var(name.clone()))
            {
                return primed_application(&operand);
            }
            match crate::primed_bindings::primed_value(name) {
                Some(value) => prime_distribute(&value, &[]),
                None => Expr::Prime(name.clone()),
            }
        }

        Expr::Always(e) => Expr::Always(Box::new(substitute_expr(e, subs))),
        Expr::Eventually(e) => Expr::Eventually(Box::new(substitute_expr(e, subs))),
        Expr::LeadsTo(l, r) => Expr::LeadsTo(
            Box::new(substitute_expr(l, subs)),
            Box::new(substitute_expr(r, subs)),
        ),
        Expr::WeakFairness(subscript, action) => match abstraction_in_scope() {
            Some(abstraction) if abstraction.expands_fairness => {
                abstraction.fairness(Fairness::Weak, subscript, action, subs)
            }
            _ => Expr::WeakFairness(
                Box::new(substitute_expr(subscript, subs)),
                Box::new(substitute_expr(action, subs)),
            ),
        },
        Expr::StrongFairness(subscript, action) => match abstraction_in_scope() {
            Some(abstraction) if abstraction.expands_fairness => {
                abstraction.fairness(Fairness::Strong, subscript, action, subs)
            }
            _ => Expr::StrongFairness(
                Box::new(substitute_expr(subscript, subs)),
                Box::new(substitute_expr(action, subs)),
            ),
        },
        Expr::BoxAction(action, subscript) => Expr::BoxAction(
            Box::new(substitute_expr(action, subs)),
            Box::new(substitute_expr(subscript, subs)),
        ),
        Expr::DiamondAction(action, subscript) => Expr::DiamondAction(
            Box::new(substitute_expr(action, subs)),
            Box::new(substitute_expr(subscript, subs)),
        ),
        Expr::EnabledOp(e) => match abstraction_in_scope() {
            Some(abstraction) => abstraction.enabled(e, subs),
            None => Expr::EnabledOp(Box::new(substitute_expr(e, subs))),
        },
        Expr::InstanceEnabled(bindings, action) => {
            substitute_instance_enabled(bindings, action, subs)
        }

        Expr::QualifiedCall(inst, op, args) => Expr::QualifiedCall(
            Box::new(substitute_instance(inst, subs)),
            op.clone(),
            args.iter().map(|a| substitute_expr(a, subs)).collect(),
        ),

        Expr::LabeledAction(label, action) => {
            Expr::LabeledAction(label.clone(), Box::new(substitute_expr(action, subs)))
        }
        Expr::ReplacedConstant(name, definition) => {
            Expr::ReplacedConstant(name.clone(), Box::new(substitute_expr(definition, subs)))
        }
        Expr::RandomConstant(name, instance, body) => {
            let instance = substitute_expr(instance, subs);
            let body = substitute_expr(body, subs);
            match crate::ast::chooses_at_each_use(&instance) {
                true => body,
                false => Expr::RandomConstant(name.clone(), Box::new(instance), Box::new(body)),
            }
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
        Expr::TLCExt(operator, args) => Expr::TLCExt(
            *operator,
            args.iter().map(|arg| substitute_expr(arg, subs)).collect(),
        ),
        Expr::Community(operator, args) => Expr::Community(
            *operator,
            args.iter().map(|arg| substitute_expr(arg, subs)).collect(),
        ),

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
    fn a_recursive_function_of_a_let_is_renamed_whole() {
        let function = |name: &str, body: &str| {
            let applied =
                |argument| Expr::FnApp(Box::new(Expr::Var(var(name))), Box::new(argument));
            let sum =
                |argument| Expr::Add(Box::new(applied(argument)), Box::new(Expr::Var(var(body))));
            Expr::Let(
                var(name),
                Box::new(Expr::FnDef(
                    var("i"),
                    Box::new(Expr::Var(var("S"))),
                    Box::new(sum(Expr::Var(var("i")))),
                )),
                Box::new(sum(lit_int(1))),
            )
        };
        assert_eq!(
            substitute_expr(&function("F", "n"), &[(var("n"), Expr::Var(var("F")))]),
            function("F$0", "F")
        );
    }

    #[test]
    fn a_value_replaced_by_a_function_that_mentions_its_name_is_not_made_recursive() {
        let applied = |name: &str| {
            Expr::FnApp(
                Box::new(Expr::Var(var(name))),
                Box::new(Expr::Var(var("i"))),
            )
        };
        let bound = |name: &str, value: &Expr| {
            Expr::Let(var(name), Box::new(value.clone()), Box::new(applied(name)))
        };
        let function = Expr::FnDef(
            var("i"),
            Box::new(Expr::Var(var("S"))),
            Box::new(applied("f")),
        );
        let subs = [(var("f"), function.clone())];
        assert_eq!(
            substitute_expr(&bound("f", &Expr::Var(var("f"))), &subs),
            bound("f$0", &function)
        );
    }

    #[test]
    fn a_let_operator_is_bound_only_where_it_is_used() {
        let binding = Expr::Lit(Value::Int(1));
        let call = |name: &str| Expr::FnCall(var(name), vec![lit_int(0)]);
        let bind = |body: &Expr, scope: &Definitions| {
            bind_let_operator(&var("S"), &binding, body.clone(), scope)
        };
        let bound =
            |body: &Expr| Expr::Let(var("S"), Box::new(binding.clone()), Box::new(body.clone()));
        let empty = Definitions::new();
        let through: Definitions = [(var("T"), (vec![var("i")], Arc::new(call("S"))))]
            .into_iter()
            .collect();
        assert_eq!(bind(&call("T"), &empty), call("T"));
        assert_eq!(bind(&call("S"), &empty), bound(&call("S")));
        assert_eq!(bind(&call("T"), &through), bound(&call("T")));
    }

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

    #[test]
    fn an_abstract_copy_and_twin_are_shown_by_their_written_names() {
        assert_eq!(crate::ast::definition_display("I.prec$abstract"), "prec");
        assert_eq!(crate::ast::definition_display("I.prec"), "prec");
        assert_eq!(crate::ast::definition_display(".."), "..");
        assert_eq!(crate::ast::instance_display("I!J$abstract"), "I!J");
        assert_eq!(crate::ast::instance_display("Outer!I#0"), "Outer!I");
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
        let result = prime_distribute(&var_expr("x"), &[]);
        assert_eq!(result, Expr::Prime(var("x")));
    }

    #[test]
    fn prime_fn_app() {
        let expr = Expr::FnApp(Box::new(var_expr("channels")), Box::new(lit_int(1)));
        let result = prime_distribute(&expr, &[]);
        let expected = Expr::FnApp(Box::new(Expr::Prime(var("channels"))), Box::new(lit_int(1)));
        assert_eq!(result, expected);
    }

    #[test]
    fn prime_binary_add() {
        let expr = Expr::Add(Box::new(var_expr("a")), Box::new(var_expr("b")));
        let result = prime_distribute(&expr, &[]);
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
        let result = prime_distribute(&expr, &[]);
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
        let result = prime_distribute(&expr, &[]);
        assert_eq!(result, lit_int(42));
    }

    #[test]
    fn prime_record_access() {
        let expr = Expr::RecordAccess(Box::new(var_expr("state")), var("field"));
        let result = prime_distribute(&expr, &[]);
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
