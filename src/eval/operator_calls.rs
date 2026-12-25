use crate::ast::Expr;
use crate::lazy_value::without_noting;
use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;
use std::sync::Arc;

/// How many calls are kept: a search repeats the few that its operators passed as arguments
/// give, and each is looked for among all of them.
const KEPT_CALLS: usize = 32;

struct Call {
    body: Arc<Expr>,
    subs: Vec<(Arc<str>, Expr)>,
    applied: Rc<Expr>,
}

thread_local! {
    static CALLS: RefCell<VecDeque<Call>> = const { RefCell::new(VecDeque::new()) };
}

/// [`crate::substitution::applied`] for the call of the operator `params` `body` with `args`,
/// done once for calls with the same arguments, which a search repeats in each state: the
/// result depends only on the text of both. What an instance a `LET` declares reads does not,
/// so a run that has one keeps no calls.
pub(super) fn applied_call(body: &Arc<Expr>, params: &[Arc<str>], args: &[Expr]) -> Rc<Expr> {
    if let Some(applied) = CALLS.with(|calls| {
        let calls = calls.borrow();
        let known = calls.iter().find(|call| {
            Arc::ptr_eq(&call.body, body)
                && without_noting(|| call.subs.iter().map(|(_, arg)| arg).eq(args))
        });
        known.map(|call| call.applied.clone())
    }) {
        return applied;
    }
    let subs: Vec<(Arc<str>, Expr)> = params.iter().cloned().zip(args.iter().cloned()).collect();
    let applied = Rc::new(crate::substitution::applied(body, &subs));
    if !crate::substitution::has_let_instance() {
        CALLS.with(|calls| {
            let mut calls = calls.borrow_mut();
            if calls.len() == KEPT_CALLS {
                calls.pop_back();
            }
            calls.push_front(Call {
                body: body.clone(),
                subs,
                applied: applied.clone(),
            });
        });
    }
    applied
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
}
