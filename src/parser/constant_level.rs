//! The definitions without arguments that the parser leaves as names. TLC evaluates one whose
//! value no state changes once, before the search, and walks an equal formula written in an
//! action at each step. Where a step can run a side effect, the use of the definition has to be
//! told from the formula.

use std::sync::Arc;

use super::lexing::Parser;
use crate::ast::{Expr, TlcExtOperator};
use crate::eval::{binder_names, for_each_part, names_in, visit_subexpressions};

/// What the parser knows of the value of an expression, the least certain last.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Level {
    Constant,
    /// It calls an operator of an instance or one that is not defined yet.
    Unknown,
    Varies,
}

impl Parser {
    /// In a specification with a side effect, records what is known of the definition `name`,
    /// whose `body` was just parsed: whether it is or can be a constant, and whether its uses
    /// are left as names. They are where it can be a constant, for the walker to find out. A
    /// definition that uses a name of another module is known to be one when the module is
    /// parsed again with that name among its `imported_constants`.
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
        let level = self.level(body, &bound);
        match level {
            Level::Constant => self.constant_definitions.insert(name.clone()),
            Level::Unknown => self.undecided_definitions.insert(name.clone()),
            Level::Varies => false,
        };
        if params.is_none()
            && level != Level::Varies
            && can_branch(body, &|name| {
                self.is_declared_constant(name) || self.overrides_here(name)
            })
        {
            self.named_definitions.insert(name.clone());
        }
    }

    /// `body`, that of the definition `name` without parameters, as an [`Expr::RandomConstant`]
    /// when it is a constant that makes a random choice. The parser tells one that uses nothing
    /// but built-in operators and the constants of its module. The modules together tell the
    /// others, which are among the `random_constants` when the module is parsed again. A
    /// `RECURSIVE` operator chooses again when it uses itself, or it would never end. A filter
    /// `{x \in S : P}` becomes `{x \in S : [x \in Any |-> P][x]}`, whose function is the constant,
    /// so that an element is looked for without the others.
    pub(super) fn with_one_choice(&self, name: &Arc<str>, body: Expr) -> Expr {
        let is_function = matches!(body, Expr::FnDef(..));
        if !self.chooses_at_random || (self.recursive_names.contains(name) && !is_function) {
            return body;
        }
        let used = names_in(&body);
        let bound = binder_names(&body);
        let applies_itself = is_function && used.contains(name);
        let is_bound = |used: &Arc<str>| {
            used.starts_with('$') || bound.contains(used) || (applies_itself && used == name)
        };
        let is_built_in = |used: &Arc<str>| {
            super::builtin_arity(used).is_some() || matches!(used.as_ref(), "BOOLEAN" | "STRING")
        };
        let is_random_constant = self.random_constants.contains(name)
            || (visit_subexpressions(&body, &|part| matches!(part, Expr::RandomElement(_)))
                && !visit_subexpressions(&body, &|part| {
                    crate::eval::is_changing(part) || matches!(part, Expr::QualifiedCall(..))
                })
                && used.iter().all(|used| {
                    is_bound(used) || is_built_in(used) || self.constants.contains(used)
                }));
        if !is_random_constant {
            return body;
        }
        let body = match applies_itself {
            true => {
                let own: Arc<str> = format!("{name}$own").into();
                let subs = [(name.clone(), Expr::Var(own.clone()))];
                let function = crate::substitution::substitute_expr(&body, &subs);
                Expr::Let(own.clone(), Box::new(function), Box::new(Expr::Var(own)))
            }
            false => body,
        };
        let with_choice = |body: Expr| self.random_constant(name, body);
        match body {
            Expr::SetFilter(param, domain, condition)
                if !visit_subexpressions(&domain, &|part| {
                    matches!(part, Expr::RandomElement(_))
                }) =>
            {
                let chosen = Expr::FnDef(param.clone(), Box::new(Expr::Any), condition);
                let holds = Expr::FnApp(
                    Box::new(with_choice(chosen)),
                    Box::new(Expr::Var(param.clone())),
                );
                Expr::SetFilter(param, domain, Box::new(holds))
            }
            body => with_choice(body),
        }
    }

    fn random_constant(&self, name: &Arc<str>, body: Expr) -> Expr {
        let module = self.module_name.as_deref().unwrap_or_default();
        let instance = Expr::Var(crate::ast::INSTANCE_NAME.into());
        Expr::RandomConstant(
            format!("{module}!{name}").into(),
            Box::new(instance),
            Box::new(body),
        )
    }

    fn level(&self, expr: &Expr, bound: &[Arc<str>]) -> Level {
        let of_name = |name: &Arc<str>| {
            if !bound.contains(name) && self.overrides_here(name) {
                return Level::Unknown;
            }
            let is_constant = name.starts_with('$')
                || (name.ends_with('$') && crate::ast::infix_symbol(name).is_none())
                || bound.contains(name)
                || self.is_declared_constant(name)
                || self.constant_definitions.contains(name)
                || super::builtin_arity(name).is_some()
                || matches!(name.as_ref(), "BOOLEAN" | "STRING");
            match is_constant {
                true => Level::Constant,
                false
                    if self.recursive_names.contains(name)
                        || self.undecided_definitions.contains(name)
                        || self.imported_candidates.contains(name) =>
                {
                    Level::Unknown
                }
                false => Level::Varies,
            }
        };
        let mut level = match expr {
            Expr::Var(name) | Expr::FnCall(name, _) | Expr::CustomOp(name, ..) => of_name(name),
            Expr::QualifiedCall(instance, _, args) => {
                return self.level_of_call(instance, args, bound);
            }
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
            | Expr::Unparsed(_)
            | Expr::TLCGet(_)
            | Expr::TLCExt(TlcExtOperator::Trace | TlcExtOperator::GetOrDefault, _)
            | Expr::RandomElement(_)
            | Expr::JavaTime
            | Expr::SystemTime => Level::Varies,
            _ => Level::Constant,
        };
        for_each_part(expr, &mut |part| level = level.max(self.level(part, bound)));
        level
    }

    /// The level of a call of an operator of `instance` with `args`.
    fn level_of_call(&self, instance: &Expr, args: &[Expr], bound: &[Arc<str>]) -> Level {
        let instance_args = match instance {
            Expr::Var(_) => &[][..],
            Expr::FnCall(_, args) => &args[..],
            _ => return Level::Varies,
        };
        let of_args = instance_args.iter().chain(args);
        of_args.fold(Level::Unknown, |level, arg| {
            level.max(self.level(arg, bound))
        })
    }

    fn is_declared_constant(&self, name: &Arc<str>) -> bool {
        self.constants.contains(name) || self.imported_constants.contains(name)
    }
}

/// Whether a walk of `expr` as an action can take more than one branch: it reaches a `\/`, a
/// `\E`, a call, or a name for which `is_constant` holds, since the cfg may replace a constant
/// by a definition that does.
pub(crate) fn can_branch(expr: &Expr, is_constant: &dyn Fn(&Arc<str>) -> bool) -> bool {
    let branches = |part: &Expr| can_branch(part, is_constant);
    match expr {
        Expr::Or(..)
        | Expr::Exists(..)
        | Expr::FnCall(..)
        | Expr::CustomOp(..)
        | Expr::QualifiedCall(..) => true,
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
