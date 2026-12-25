use super::ast_utils::{names_of, parameterized_let_op, visit_subexpressions};
use super::{Definitions, Env};
use crate::ast::{Expr, Value};
use crate::lazy_value::without_noting;
use crate::scopes::outline_of_call;
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;

/// How many calls are kept: a search repeats those that its operators passed as arguments
/// give, a recursive one a call for each level.
const KEPT_CALLS: usize = 256;

struct Call {
    body: Arc<Expr>,
    subs: Vec<(Arc<str>, Expr)>,
    applied: Rc<Expr>,
}

/// The most uses of a parameter that its argument is written out for.
const MAX_WRITTEN_USES: usize = 8;

/// The body of an operator, and which of its parameters it uses more often than
/// [`MAX_WRITTEN_USES`].
type Repeated = (Arc<Expr>, Rc<[bool]>);

/// The body of a definition, and whether it [`may_be_costly`].
type Costly = (Arc<Expr>, bool);

thread_local! {
    static CALLS: RefCell<HashMap<u64, Call>> = RefCell::new(HashMap::new());
    static IN_INSTANCES: Cell<Option<bool>> = const { Cell::new(None) };
    static COSTLY_INSTANCES: Cell<Option<bool>> = const { Cell::new(None) };
    static REPEATED: RefCell<HashMap<usize, Repeated>> = RefCell::new(HashMap::new());
    static COSTLY: RefCell<HashMap<usize, Costly>> = RefCell::new(HashMap::new());
}

/// Whether a parameterized instance has a part that `is_sensitive`, looked for once in a run.
pub(super) fn parameterized_instances_have(is_sensitive: &dyn Fn(&Expr) -> bool) -> bool {
    IN_INSTANCES.get().unwrap_or_else(|| {
        let found = super::global_state::any_in_parameterized_instances(&|text| {
            visit_subexpressions(text, is_sensitive)
        });
        IN_INSTANCES.set(Some(found));
        found
    })
}

/// Which of `params` the operator `body` uses so often that an argument written out for one
/// would multiply with every operator it goes through, looked up by the address of `body`,
/// which the table holds.
pub(super) fn repeated_parameters(body: &Arc<Expr>, params: &[Arc<str>]) -> Rc<[bool]> {
    let key = Arc::as_ptr(body) as usize;
    let known = REPEATED.with(|repeated| repeated.borrow().get(&key).map(|(_, r)| r.clone()));
    known.unwrap_or_else(|| {
        let uses = RefCell::new(vec![0usize; params.len()]);
        visit_subexpressions(body, &|part| {
            if let Expr::Var(name) | Expr::Prime(name) = part
                && let Some(place) = params.iter().position(|param| param == name)
            {
                uses.borrow_mut()[place] += 1;
            }
            false
        });
        let is_repeated = |uses| uses > MAX_WRITTEN_USES;
        let found: Rc<[bool]> = uses.into_inner().into_iter().map(is_repeated).collect();
        REPEATED.with(|repeated| {
            let mut repeated = repeated.borrow_mut();
            if repeated.len() == KEPT_CALLS {
                repeated.clear();
            }
            repeated.insert(key, (body.clone(), found.clone()));
        });
        found
    })
}

/// Whether evaluating `expr` where its operator might not have needed it could take without
/// end or very long: it reaches an operator or function that uses itself, or a set that grows
/// exponentially, or an operator of an instance where one of them does.
pub(super) fn may_be_costly(expr: &Expr, defs: &Definitions) -> bool {
    is_costly_inside(expr, defs, &RefCell::new(Vec::new()))
}

/// How many parts an expression that [`is_simple`] has at most, with those of the
/// definitions it uses, counted at each use.
const MAX_SIMPLE_PARTS: usize = 1000;

/// Whether evaluating `expr` takes little time whatever its values are: it is a small
/// combination of literals, names and definitions without parameters by the operators of
/// logic and arithmetic, comparisons, `IF` and listed sets, tuples and records, and the
/// constants it names have small listed values in `constants`. Whatever else it has, such
/// as a call or a bound name, counts as not simple.
pub(crate) fn is_simple(expr: &Expr, constants: &Env, defs: &Definitions) -> bool {
    has_simple_parts(expr, constants, defs, &mut { MAX_SIMPLE_PARTS })
}

/// Counts one more part, when `left` allows it.
fn takes_part(left: &mut usize) -> bool {
    let fewer = left.checked_sub(1);
    *left = fewer.unwrap_or(0);
    fewer.is_some()
}

fn has_simple_parts(expr: &Expr, constants: &Env, defs: &Definitions, left: &mut usize) -> bool {
    if !takes_part(left) {
        return false;
    }
    let mut are_simple = |parts: &[&Expr]| {
        parts
            .iter()
            .all(|part| has_simple_parts(part, constants, defs, left))
    };
    match expr {
        Expr::Lit(_) => true,
        Expr::Var(name) => match defs.get(name) {
            Some((params, body)) => params.is_empty() && are_simple(&[body]),
            None => constants
                .get(name)
                .is_none_or(|value| is_small_and_listed(value, left)),
        },
        Expr::Not(a)
        | Expr::Neg(a)
        | Expr::LabeledAction(_, a)
        | Expr::RecordAccess(a, _)
        | Expr::TupleAccess(a, _) => are_simple(&[a]),
        Expr::And(a, b)
        | Expr::Or(a, b)
        | Expr::Implies(a, b)
        | Expr::Equiv(a, b)
        | Expr::Eq(a, b)
        | Expr::Neq(a, b)
        | Expr::In(a, b)
        | Expr::NotIn(a, b)
        | Expr::Add(a, b)
        | Expr::Sub(a, b)
        | Expr::Mul(a, b)
        | Expr::Div(a, b)
        | Expr::Mod(a, b)
        | Expr::Lt(a, b)
        | Expr::Le(a, b)
        | Expr::Gt(a, b)
        | Expr::Ge(a, b) => are_simple(&[a, b]),
        Expr::If(a, b, c) => are_simple(&[a, b, c]),
        Expr::SetEnum(parts) | Expr::TupleLit(parts) => {
            are_simple(&parts.iter().collect::<Vec<_>>())
        }
        Expr::RecordLit(fields) => {
            are_simple(&fields.iter().map(|(_, part)| part).collect::<Vec<_>>())
        }
        _ => false,
    }
}

/// Whether `value` has at most `left` parts, all listed, so that comparing it takes little
/// time: a set or function over `Nat` may take any time at each element.
fn is_small_and_listed(value: &Value, left: &mut usize) -> bool {
    takes_part(left)
        && match value {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::IntSet(_) => {
                true
            }
            Value::Set(members) => members.iter().all(|part| is_small_and_listed(part, left)),
            Value::Tuple(items) => items.iter().all(|part| is_small_and_listed(part, left)),
            Value::Record(fields) => fields.values().all(|part| is_small_and_listed(part, left)),
            Value::Fn(entries) => entries.iter().all(|(argument, result)| {
                is_small_and_listed(argument, left) && is_small_and_listed(result, left)
            }),
            Value::InfiniteSet(_) | Value::LazySet(_) | Value::LazyFn(_) => false,
        }
}

fn is_costly_inside(expr: &Expr, defs: &Definitions, inside: &RefCell<Vec<Arc<str>>>) -> bool {
    visit_subexpressions(expr, &|part| {
        let is_costly = match part {
            Expr::Powerset(_)
            | Expr::FunctionSet(..)
            | Expr::RecordSet(_)
            | Expr::Cartesian(_)
            | Expr::SubBag(_)
            | Expr::Permutations(_) => true,
            Expr::QualifiedCall(..) => instances_may_be_costly(),
            Expr::Let(name, binding, _) => {
                let is_definition =
                    matches!(**binding, Expr::FnDef(..)) || parameterized_let_op(binding).is_some();
                crate::substitution::is_forward(name)
                    || (is_definition
                        && super::ast_utils::mentions(binding, name)
                        && !is_function_on_listed(binding))
            }
            _ => false,
        };
        is_costly
            || names_of(part)
                .iter()
                .any(|name| is_costly_definition(name, defs, inside))
    })
}

/// Whether `expr` is a function on an interval or a listed set, which has a value or an error
/// for each element although it uses itself.
fn is_function_on_listed(expr: &Expr) -> bool {
    matches!(expr, Expr::FnDef(_, domain, _)
        if matches!(**domain, Expr::SetRange(..) | Expr::SetEnum(_)))
}

/// Whether an operator of an instance of the run [`may_be_costly`], looked for once in a run.
fn instances_may_be_costly() -> bool {
    COSTLY_INSTANCES.get().unwrap_or_else(|| {
        COSTLY_INSTANCES.set(Some(true));
        let found = super::global_state::instance_definitions()
            .iter()
            .any(|definitions| {
                definitions.iter().any(|(name, _)| {
                    is_costly_definition(name, definitions, &RefCell::new(Vec::new()))
                })
            });
        COSTLY_INSTANCES.set(Some(found));
        found
    })
}

fn is_costly_definition(
    name: &Arc<str>,
    defs: &Definitions,
    inside: &RefCell<Vec<Arc<str>>>,
) -> bool {
    let Some((_, body)) = defs.get(name) else {
        return false;
    };
    if let Some(at) = inside.borrow().iter().rposition(|outer| outer == name) {
        return at + 1 < inside.borrow().len() || !is_function_on_listed(body);
    }
    let key = Arc::as_ptr(body) as usize;
    if let Some(known) = COSTLY.with(|costly| costly.borrow().get(&key).map(|(_, is)| *is)) {
        return known;
    }
    inside.borrow_mut().push(name.clone());
    let found = is_costly_inside(body, defs, inside);
    inside.borrow_mut().pop();
    COSTLY.with(|costly| {
        let mut costly = costly.borrow_mut();
        if costly.len() == KEPT_CALLS {
            costly.clear();
        }
        costly.insert(key, (body.clone(), found));
    });
    found
}

/// [`crate::substitution::applied`] for the call of the operator `params` `body` with `args`,
/// done once for calls with the same arguments, which a search repeats in each state: the
/// result depends only on the text of both. What an instance a `LET` declares reads does not,
/// so a run that has one keeps no calls.
pub(super) fn applied_call(body: &Arc<Expr>, params: &[Arc<str>], args: &[Expr]) -> Rc<Expr> {
    if crate::substitution::has_let_instance() {
        return Rc::new(crate::substitution::applied(body, &bound(params, args)));
    }
    let key = outline_of_call(body, args);
    let known = CALLS.with(|calls| {
        let calls = calls.borrow();
        let call = calls.get(&key).filter(|call| {
            Arc::ptr_eq(&call.body, body)
                && without_noting(|| call.subs.iter().map(|(_, arg)| arg).eq(args))
        });
        call.map(|call| call.applied.clone())
    });
    known.unwrap_or_else(|| {
        let subs = bound(params, args);
        let applied = Rc::new(crate::substitution::applied(body, &subs));
        CALLS.with(|calls| {
            let mut calls = calls.borrow_mut();
            if calls.len() == KEPT_CALLS {
                calls.clear();
            }
            calls.insert(
                key,
                Call {
                    body: body.clone(),
                    subs,
                    applied: applied.clone(),
                },
            );
        });
        applied
    })
}

fn bound(params: &[Arc<str>], args: &[Expr]) -> Vec<(Arc<str>, Expr)> {
    params.iter().cloned().zip(args.iter().cloned()).collect()
}

/// Drops the calls of the run in progress.
pub(super) fn forget_calls() {
    CALLS.with(|calls| calls.borrow_mut().clear());
    REPEATED.with(|repeated| repeated.borrow_mut().clear());
    COSTLY.with(|costly| costly.borrow_mut().clear());
    IN_INSTANCES.set(None);
    COSTLY_INSTANCES.set(None);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Env, IntDomain, Value};
    use crate::eval::{Definitions, infinite_sets};
    use crate::lazy_value::is_undecided_noted;

    /// Whether two sets held by their parts are equal is an error to ask, which looking up a
    /// call must not raise.
    #[test]
    fn arguments_with_sets_held_by_their_parts_are_told_apart_without_an_undecided_comparison() {
        let param: Arc<str> = Arc::from("p");
        let body = Arc::new(Expr::Var(param.clone()));
        let above_in_nat = |least| {
            let number: Arc<str> = Arc::from("m");
            let least = Expr::Lit(Value::Int(least));
            let above = Expr::Gt(Box::new(Expr::Var(number.clone())), Box::new(least));
            let nat = Value::IntSet(IntDomain::Nat);
            infinite_sets::filter(&number, nat, &above, &Env::new(), &Definitions::new())
        };
        for least in [5, 6] {
            let arg = Expr::Lit(above_in_nat(least));
            applied_call(&body, std::slice::from_ref(&param), &[arg]);
            assert!(!is_undecided_noted());
        }
        forget_calls();
    }

    /// Large arguments that differ in one member take turns without pushing each other's
    /// call out, and equal small ones find the same call.
    #[test]
    fn calls_with_large_arguments_of_the_same_size_are_kept_side_by_side() {
        let param: Arc<str> = Arc::from("p");
        let body = Arc::new(Expr::Var(param.clone()));
        let up_to = |last| Expr::Lit(Value::set((1..last).map(Value::Int).collect()));
        let call = |arg: &Expr| {
            applied_call(
                &body,
                std::slice::from_ref(&param),
                std::slice::from_ref(arg),
            )
        };
        let (first, second) = (up_to(100), up_to(101));
        let (of_first, of_second) = (call(&first), call(&second));
        assert_eq!((&*of_first, &*of_second), (&first, &second));
        assert!(Rc::ptr_eq(&of_first, &call(&first)));
        assert!(Rc::ptr_eq(&of_second, &call(&second)));
        assert!(Rc::ptr_eq(&call(&up_to(3)), &call(&up_to(3))));
        assert!(!Rc::ptr_eq(&call(&up_to(3)), &call(&up_to(4))));
        forget_calls();
    }
}
