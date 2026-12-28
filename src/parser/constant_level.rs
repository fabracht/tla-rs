//! The definitions without arguments that the parser leaves as names. TLC evaluates one whose
//! value no state changes once, before the search, and walks an equal formula written in an
//! action at each step. Where a step can run a side effect, the use of the definition has to be
//! told from the formula. One that makes a random choice has one value for the whole run, which
//! the search is given before it starts.

use std::sync::Arc;

use super::lexing::Parser;
use crate::ast::{Expr, TlcExtOperator};
use crate::eval::{binder_names, for_each_part, visit_subexpressions};

impl Parser {
    /// In a specification with a side effect, records what is known of the definition `name`,
    /// whose `body` was just parsed: whether it is a constant, and if so whether its uses are
    /// left as names. A definition that uses
    /// a name of another module is known to be one when the module is parsed again with that
    /// name among its `imported_constants`.
    pub(super) fn classify_definition(
        &mut self,
        name: &Arc<str>,
        params: Option<&[Arc<str>]>,
        body: &Expr,
    ) {
        if !self.has_side_effect {
            return;
        }
        let bound: Vec<Arc<str>> = std::iter::once(name)
            .chain(params.unwrap_or_default())
            .cloned()
            .chain(binder_names(body))
            .collect();
        if !self.is_constant(body, &bound) {
            return;
        }
        self.constant_definitions.insert(name.clone());
        if params.is_none()
            && (can_branch(body, &|name| self.is_declared_constant(name))
                || chooses_at_random(body))
        {
            self.named_definitions.insert(name.clone());
        }
    }

    fn is_constant(&self, expr: &Expr, bound: &[Arc<str>]) -> bool {
        let is_known = |name: &Arc<str>| {
            name.starts_with('$')
                || name.ends_with('$')
                || bound.contains(name)
                || self.is_declared_constant(name)
                || self.constant_definitions.contains(name)
                || super::builtin_arity(name).is_some()
                || matches!(name.as_ref(), "BOOLEAN" | "STRING")
        };
        let is_constant_itself = match expr {
            Expr::Var(name) | Expr::FnCall(name, _) | Expr::CustomOp(name, ..) => is_known(name),
            Expr::Prime(_)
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
            | Expr::QualifiedCall(..)
            | Expr::Unparsed(_)
            | Expr::TLCGet(_)
            | Expr::TLCExt(TlcExtOperator::Trace | TlcExtOperator::GetOrDefault, _)
            | Expr::JavaTime
            | Expr::SystemTime => false,
            _ => true,
        };
        let mut is_constant = is_constant_itself;
        for_each_part(expr, &mut |part| {
            is_constant = is_constant && self.is_constant(part, bound);
        });
        is_constant
    }

    fn is_declared_constant(&self, name: &Arc<str>) -> bool {
        self.constants.contains(name) || self.imported_constants.contains(name)
    }
}

/// Whether a part of `expr` is a `RandomElement`.
pub(crate) fn chooses_at_random(expr: &Expr) -> bool {
    visit_subexpressions(expr, &|part| matches!(part, Expr::RandomElement(_)))
}

/// Whether a walk of `expr` as an action can take more than one branch: it reaches a `\/`, a
/// `\E`, a call, or a name for which `is_constant` holds, since the cfg may replace a constant
/// by a definition that does.
pub(crate) fn can_branch(expr: &Expr, is_constant: &dyn Fn(&Arc<str>) -> bool) -> bool {
    let branches = |part: &Expr| can_branch(part, is_constant);
    match expr {
        Expr::Or(..) | Expr::Exists(..) | Expr::FnCall(..) | Expr::CustomOp(..) => true,
        Expr::Var(name) => is_constant(name),
        Expr::And(left, right) | Expr::Let(_, left, right) => branches(left) || branches(right),
        Expr::If(_, chosen, other) => branches(chosen) || branches(other),
        Expr::Case(cases) => cases.iter().any(|(_, body)| branches(body)),
        Expr::Forall(_, _, body) | Expr::Implies(_, body) | Expr::LabeledAction(_, body) => {
            branches(body)
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use crate::ast::Expr;

    fn body_of_user(printed: &str) -> Expr {
        let source = format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nCONSTANT N\nUpto(m) == 0..m\n\
             Time == Upto(N)\nUser == Time\nOther == {printed}\n====\n"
        );
        let spec = crate::parser::parse(&source).unwrap();
        spec.definitions["User"].1.as_ref().clone()
    }

    #[test]
    fn a_use_is_left_as_a_name_only_in_a_module_with_a_side_effect() {
        assert!(!matches!(body_of_user("TRUE"), Expr::Var(_)));
        assert!(matches!(body_of_user("PrintT(1)"), Expr::Var(name) if *name == *"Time"));
    }
}
