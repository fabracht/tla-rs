use crate::ast::Expr;
use crate::lazy_value::without_noting;
use crate::scopes::outline_of_call;
use std::cell::RefCell;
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

thread_local! {
    static CALLS: RefCell<HashMap<u64, Call>> = RefCell::new(HashMap::new());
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
