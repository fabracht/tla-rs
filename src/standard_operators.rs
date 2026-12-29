//! What the operators of the standard modules stand for.

use std::sync::Arc;

use crate::ast::{Expr, infix_key};
use crate::parser;
use crate::stdlib::definition_seen_through;
use crate::substitution::substitute_expr;

/// The expression a binary operator applied to two operands stands for.
pub(crate) type BinaryOperator = fn(Box<Expr>, Box<Expr>) -> Expr;

/// The infix operators of the standard modules, by their symbols, each with the
/// standard module that defines it and the expression it stands for.
pub(crate) const STANDARD_INFIX_OPERATORS: [(&str, &str, BinaryOperator); 17] = [
    ("Naturals", "+", Expr::Add),
    ("Naturals", "-", Expr::Sub),
    ("Naturals", "*", Expr::Mul),
    ("Naturals", "^", Expr::Exp),
    ("Naturals", "<", Expr::Lt),
    ("Naturals", ">", Expr::Gt),
    ("Naturals", "leq", Expr::Le),
    ("Naturals", "geq", Expr::Ge),
    ("Naturals", "%", Expr::Mod),
    ("Naturals", "div", Expr::Div),
    ("Naturals", "..", Expr::SetRange),
    ("Sequences", "o", Expr::Concat),
    ("TLC", ":>", Expr::SingleFn),
    ("TLC", "@@", Expr::FnMerge),
    ("Bags", "oplus", Expr::BagAdd),
    ("Bags", "ominus", Expr::BagSub),
    ("Bags", "sqsubseteq", Expr::SqSubseteq),
];

/// What `operator` of the standard `module` stands for, applied to `args`, as an instance of the
/// module shows it; `None` when the module does not show it or it takes another number.
pub(crate) fn standard_application(module: &str, operator: &str, args: &[Expr]) -> Option<Expr> {
    if definition_seen_through(module, operator).is_some() {
        let (params, body) = parser::builtin_definition(operator)?;
        return (params.len() == args.len()).then(|| {
            let applied: Vec<(Arc<str>, Expr)> =
                params.into_iter().zip(args.iter().cloned()).collect();
            substitute_expr(&body, &applied)
        });
    }
    let [left, right] = args else {
        return None;
    };
    STANDARD_INFIX_OPERATORS
        .iter()
        .find(|(writer, symbol, _)| {
            let is_shown = *writer == module || (*writer == "Naturals" && module == "Integers");
            is_shown && *infix_key(symbol) == *operator
        })
        .map(|(_, _, apply)| apply(Box::new(left.clone()), Box::new(right.clone())))
}
