//! `LET q == x IN Inc(q)` with `Inc(a) == a' = a + 1`: the step primes what `q` stands
//! for, which the value of `x` has lost, so `x` takes the place of `q`. The parser does
//! this for what it inlines. An infix operator, and an operator of a module the spec
//! extends, are calls it cannot see into, so they are looked at here, where the
//! definitions are known.

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;

use crate::ast::{Expr, FairnessConstraint, Spec};
use crate::eval::{Definitions, parameterized_let_op, primes_parameter, visit_subexpressions};
use crate::substitution::substitute_expr;

thread_local! {
    static OPERATORS: RefCell<Option<Rc<Definitions>>> = const { RefCell::new(None) };
}

/// Restores what [`OPERATORS`] held when dropped.
struct RestoreOperators(Option<Rc<Definitions>>);

impl Drop for RestoreOperators {
    fn drop(&mut self) {
        let previous = self.0.take();
        OPERATORS.with(|cell| *cell.borrow_mut() = previous);
    }
}

/// Whether [`substitute`] is running and `body` primes `name` through an operator.
pub(crate) fn is_primed_binding(name: &Arc<str>, body: &Expr) -> bool {
    OPERATORS
        .with(|cell| cell.borrow().clone())
        .is_some_and(|operators| primes_parameter(body, std::slice::from_ref(name), &operators))
}

/// Replaces the primed `LET` names in everything `spec` checks.
pub(crate) fn substitute_in_spec(spec: &mut Spec) {
    let operators = Rc::new(priming(&spec.definitions));
    let replace = |expr: &mut Expr| {
        if let Some(replaced) = substitute(expr, &operators) {
            *expr = replaced;
        }
    };
    for (_, body) in spec.definitions.values_mut() {
        if let Some(replaced) = substitute(body, &operators) {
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

/// The operators of `definitions` that prime a parameter, themselves or through others.
fn priming(definitions: &Definitions) -> Definitions {
    definitions
        .iter()
        .filter(|(_, (params, body))| {
            !params.is_empty() && primes_parameter(body, params, definitions)
        })
        .map(|(name, definition)| (name.clone(), definition.clone()))
        .collect()
}

/// `expr` with each `LET` name that `operators`, or a `LET` operator of `expr`, prime
/// replaced by what it is bound to; `None` when there is none.
fn substitute(expr: &Expr, operators: &Rc<Definitions>) -> Option<Expr> {
    let local = let_operators(expr);
    let operators = match local.is_empty() {
        true => operators.clone(),
        false => {
            let mut all = operators.as_ref().clone();
            all.extend(local);
            Rc::new(priming(&all))
        }
    };
    if operators.is_empty() {
        return None;
    }
    let _restore = RestoreOperators(OPERATORS.with(|cell| cell.replace(Some(operators))));
    let has_primed = visit_subexpressions(expr, &|e| match e {
        Expr::Let(name, binding, body) => is_value(binding) && is_primed_binding(name, body),
        _ => false,
    });
    has_primed.then(|| substitute_expr(expr, &[]))
}

fn let_operators(expr: &Expr) -> Definitions {
    let found = RefCell::new(Definitions::new());
    visit_subexpressions(expr, &|e| {
        if let Expr::Let(name, binding, _) = e
            && let Some((params, body)) = parameterized_let_op(binding)
        {
            found
                .borrow_mut()
                .insert(name.clone(), (params, Arc::new(body.clone())));
        }
        false
    });
    found.into_inner()
}

fn is_value(binding: &Expr) -> bool {
    !matches!(binding, Expr::FnDef(..) | Expr::Lambda(..))
        && parameterized_let_op(binding).is_none()
}
