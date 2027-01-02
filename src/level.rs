use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::ast::{DefinitionMap, Expr};
use crate::eval::{Definition, GivenInstances};

/// The level of a TLA+ expression: whether its value depends on nothing, on a state,
/// on a step, or on a whole behavior.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Level {
    Constant,
    State,
    Action,
    Temporal,
}

/// Two measures of an expression's level. `exact` is SANY's: a `LET` has the level
/// of its body, and an operator application that of the operator's body with each
/// parameter at its argument's level, so an action used only under `ENABLED` leaves
/// no trace. `bound` is the coarser bound TLC classifies a `PROPERTY` by: a `LET`
/// also counts its definitions, and an application its arguments, used or not.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Levels {
    pub exact: Level,
    pub bound: Level,
}

impl Levels {
    const CONSTANT: Levels = Levels::both(Level::Constant);

    const fn both(level: Level) -> Self {
        Levels {
            exact: level,
            bound: level,
        }
    }

    fn max(self, other: Levels) -> Levels {
        Levels {
            exact: self.exact.max(other.exact),
            bound: self.bound.max(other.bound),
        }
    }
}

#[derive(Clone)]
enum Local {
    Value(Levels),
    Operator(Vec<Arc<str>>, Expr),
    /// A recursive operator inside its own body, which adds nothing to the level of the rest.
    InProgress,
}

/// Computes [`Levels`] over a module's variables and definitions. Each definition
/// is analysed once per combination of argument levels, so the work is linear in the
/// size of the definitions however often they are called. Only what the module
/// itself defines is consulted: an operator of an `INSTANCE` (`I!Op`) is taken at
/// the level of its arguments. [`LevelAnalysis::in_run`] knows more.
pub struct LevelAnalysis<'a> {
    vars: &'a [Arc<str>],
    defs: &'a DefinitionMap,
    applications: HashMap<(Arc<str>, Vec<Levels>), Levels>,
    in_progress: HashSet<Arc<str>>,
    instances: Option<GivenInstances>,
}

impl<'a> LevelAnalysis<'a> {
    pub fn new(vars: &'a [Arc<str>], defs: &'a DefinitionMap) -> Self {
        LevelAnalysis {
            vars,
            defs,
            applications: HashMap::new(),
            in_progress: HashSet::new(),
            instances: None,
        }
    }

    /// The analysis in a run, whose instances are loaded. The `exact` level counts what an operator
    /// of an instance does, an operator that is given to another by its name, and the arguments of
    /// a recursive call. SANY refuses some expressions by these and TLC classifies a `PROPERTY`
    /// without them, so [`LevelAnalysis::new`] leaves them out.
    pub(crate) fn in_run(vars: &'a [Arc<str>], defs: &'a DefinitionMap) -> Self {
        LevelAnalysis {
            instances: Some(GivenInstances::default()),
            ..Self::new(vars, defs)
        }
    }

    pub fn levels(&mut self, expr: &Expr) -> Levels {
        self.levels_in(expr, &mut Vec::new())
    }

    fn levels_in(&mut self, expr: &Expr, locals: &mut Vec<(Arc<str>, Local)>) -> Levels {
        match expr {
            Expr::Prime(_) | Expr::Unchanged(_) => Levels::both(Level::Action),
            Expr::EnabledOp(_) | Expr::InstanceEnabled(..) => Levels::both(Level::State),
            Expr::Always(_)
            | Expr::Eventually(_)
            | Expr::LeadsTo(_, _)
            | Expr::WeakFairness(_, _)
            | Expr::StrongFairness(_, _)
            | Expr::BoxAction(_, _)
            | Expr::DiamondAction(_, _) => Levels::both(Level::Temporal),
            Expr::Var(name) => self.name_levels(name, locals),
            Expr::Lit(_)
            | Expr::OldValue
            | Expr::Unbounded(..)
            | Expr::Unparsed(_)
            | Expr::Any
            | Expr::EmptyBag
            | Expr::JavaTime
            | Expr::SystemTime => Levels::CONSTANT,
            Expr::Not(e)
            | Expr::Neg(e)
            | Expr::Cardinality(e)
            | Expr::IsFiniteSet(e)
            | Expr::Powerset(e)
            | Expr::BigUnion(e)
            | Expr::Domain(e)
            | Expr::Len(e)
            | Expr::Head(e)
            | Expr::Tail(e)
            | Expr::TransitiveClosure(e)
            | Expr::ReflexiveTransitiveClosure(e)
            | Expr::SeqSet(e)
            | Expr::PrintT(e)
            | Expr::Permutations(e)
            | Expr::TLCToString(e)
            | Expr::RandomElement(e)
            | Expr::TLCGet(e)
            | Expr::TLCEval(e)
            | Expr::IsABag(e)
            | Expr::BagToSet(e)
            | Expr::SetToBag(e)
            | Expr::BagUnion(e)
            | Expr::SubBag(e)
            | Expr::BagCardinality(e)
            | Expr::RecordAccess(e, _)
            | Expr::TupleAccess(e, _)
            | Expr::LabeledAction(_, e)
            | Expr::ReplacedConstant(_, e)
            | Expr::RandomConstant(_, _, e) => self.levels_in(e, locals),
            Expr::And(l, r)
            | Expr::Or(l, r)
            | Expr::Implies(l, r)
            | Expr::Equiv(l, r)
            | Expr::Eq(l, r)
            | Expr::Neq(l, r)
            | Expr::Lt(l, r)
            | Expr::Le(l, r)
            | Expr::Gt(l, r)
            | Expr::Ge(l, r)
            | Expr::Add(l, r)
            | Expr::Sub(l, r)
            | Expr::Mul(l, r)
            | Expr::Div(l, r)
            | Expr::Mod(l, r)
            | Expr::Exp(l, r)
            | Expr::BitwiseAnd(l, r)
            | Expr::ActionCompose(l, r)
            | Expr::In(l, r)
            | Expr::NotIn(l, r)
            | Expr::Union(l, r)
            | Expr::Intersect(l, r)
            | Expr::SetMinus(l, r)
            | Expr::Subset(l, r)
            | Expr::Concat(l, r)
            | Expr::Append(l, r)
            | Expr::SetRange(l, r)
            | Expr::FnApp(l, r)
            | Expr::FnMerge(l, r)
            | Expr::SingleFn(l, r)
            | Expr::FunctionSet(l, r)
            | Expr::Print(l, r)
            | Expr::Assert(l, r)
            | Expr::TLCSet(l, r)
            | Expr::SortSeq(l, r)
            | Expr::SelectSeq(l, r)
            | Expr::BagIn(l, r)
            | Expr::BagAdd(l, r)
            | Expr::BagSub(l, r)
            | Expr::BagOfAll(l, r)
            | Expr::CopiesIn(l, r)
            | Expr::SqSubseteq(l, r) => self.levels_in(l, locals).max(self.levels_in(r, locals)),
            Expr::If(a, b, c) | Expr::SubSeq(a, b, c) => self
                .levels_in(a, locals)
                .max(self.levels_in(b, locals))
                .max(self.levels_in(c, locals)),
            Expr::Forall(var, domain, body)
            | Expr::Exists(var, domain, body)
            | Expr::Choose(var, domain, body)
            | Expr::FnDef(var, domain, body)
            | Expr::SetFilter(var, domain, body)
            | Expr::SetMap(var, domain, body) => {
                let domain = self.levels_in(domain, locals);
                domain.max(self.bound_levels(std::slice::from_ref(var), body, locals))
            }
            Expr::ChooseUnbounded(var, body) => {
                self.bound_levels(std::slice::from_ref(var), body, locals)
            }
            Expr::Lambda(params, body) => self.bound_levels(params, body, locals),
            Expr::SetEnum(items)
            | Expr::TupleLit(items)
            | Expr::Cartesian(items)
            | Expr::TLCExt(_, items)
            | Expr::Community(_, items) => self.all_levels(items, locals),
            Expr::MatchesTuple(e, _, _, later) => {
                self.levels_in(e, locals)
                    .max(later.iter().fold(Levels::CONSTANT, |acc, e| {
                        acc.max(self.levels_in(e, locals))
                    }))
            }
            Expr::RecordLit(fields) | Expr::RecordSet(fields) => {
                fields.iter().fold(Levels::CONSTANT, |acc, (_, e)| {
                    acc.max(self.levels_in(e, locals))
                })
            }
            Expr::Except(base, updates) => {
                updates
                    .iter()
                    .fold(self.levels_in(base, locals), |acc, (path, value)| {
                        acc.max(self.all_levels(path, locals))
                            .max(self.levels_in(value, locals))
                    })
            }
            Expr::Case(branches) => branches.iter().fold(Levels::CONSTANT, |acc, (c, r)| {
                acc.max(self.levels_in(c, locals))
                    .max(self.levels_in(r, locals))
            }),
            Expr::FnCall(name, args) => self.application(name, args, locals),
            Expr::CustomOp(name, l, r) => {
                self.application(name, &[(**l).clone(), (**r).clone()], locals)
            }
            Expr::QualifiedCall(instance, name, args) => {
                self.instance_application(instance, name, args, locals)
            }
            Expr::Let(name, binding, body) => self.let_levels(name, binding, body, locals),
        }
    }

    fn all_levels(&mut self, items: &[Expr], locals: &mut Vec<(Arc<str>, Local)>) -> Levels {
        items.iter().fold(Levels::CONSTANT, |acc, e| {
            acc.max(self.levels_in(e, locals))
        })
    }

    fn bound_levels(
        &mut self,
        names: &[Arc<str>],
        body: &Expr,
        locals: &mut Vec<(Arc<str>, Local)>,
    ) -> Levels {
        let depth = locals.len();
        locals.extend(
            names
                .iter()
                .map(|name| (name.clone(), Local::Value(Levels::CONSTANT))),
        );
        let levels = self.levels_in(body, locals);
        locals.truncate(depth);
        levels
    }

    fn name_levels(&mut self, name: &Arc<str>, locals: &mut Vec<(Arc<str>, Local)>) -> Levels {
        if let Some(position) = locals.iter().rposition(|(bound, _)| bound == name) {
            return match &locals[position].1 {
                Local::Value(levels) => *levels,
                Local::Operator(params, _) => {
                    let arguments = vec![Levels::CONSTANT; params.len()];
                    self.local_application(position, &arguments, locals)
                }
                Local::InProgress => Levels::CONSTANT,
            };
        }
        if self.vars.contains(name) {
            return Levels::both(Level::State);
        }
        let found = self.definition(name);
        let params = found.as_ref().map_or(0, |(params, _)| params.len());
        let arguments = match self.instances {
            Some(_) => vec![Levels::CONSTANT; params],
            None => Vec::new(),
        };
        found
            .and_then(|found| self.global_application(name, &found, &arguments))
            .unwrap_or(Levels::CONSTANT)
    }

    fn let_levels(
        &mut self,
        name: &Arc<str>,
        binding: &Expr,
        body: &Expr,
        locals: &mut Vec<(Arc<str>, Local)>,
    ) -> Levels {
        let (local, definition) = match crate::eval::parameterized_let_op(binding) {
            Some((params, op_body)) => {
                let definition = self.bound_levels(&params, op_body, locals);
                (Local::Operator(params, op_body.clone()), definition)
            }
            None => {
                let definition = self.levels_in(binding, locals);
                (Local::Value(definition), definition)
            }
        };
        locals.push((name.clone(), local));
        let inner = self.levels_in(body, locals);
        locals.pop();
        Levels {
            exact: inner.exact,
            bound: inner.bound.max(definition.bound),
        }
    }

    fn application(
        &mut self,
        name: &Arc<str>,
        args: &[Expr],
        locals: &mut Vec<(Arc<str>, Local)>,
    ) -> Levels {
        let arg_levels: Vec<Levels> = args.iter().map(|arg| self.levels_in(arg, locals)).collect();
        let arguments = arg_levels
            .iter()
            .fold(Levels::CONSTANT, |acc, l| acc.max(*l));
        let position = locals.iter().rposition(|(bound, _)| bound == name);
        let body = match position.map(|position| (position, &locals[position].1)) {
            Some((position, Local::Operator(params, _))) if params.len() == args.len() => {
                self.local_application(position, &arg_levels, locals)
            }
            Some((_, Local::InProgress)) if self.instances.is_none() => Levels::CONSTANT,
            Some((_, Local::Value(operator))) if self.instances.is_some() => {
                return arguments.max(*operator);
            }
            Some(_) => return arguments,
            None => match self
                .definition(name)
                .and_then(|found| self.global_application(name, &found, &arg_levels))
            {
                Some(body) => body,
                None => return arguments,
            },
        };
        Levels {
            exact: body.exact,
            bound: body.bound.max(arguments.bound),
        }
    }

    /// The levels of the operator at `position` of `locals` applied to `arg_levels`.
    fn local_application(
        &mut self,
        position: usize,
        arg_levels: &[Levels],
        locals: &mut Vec<(Arc<str>, Local)>,
    ) -> Levels {
        let operator = std::mem::replace(&mut locals[position].1, Local::InProgress);
        let levels = match &operator {
            Local::Operator(params, body) => self.applied_body(params, body, arg_levels, locals),
            Local::Value(_) | Local::InProgress => Levels::CONSTANT,
        };
        locals[position].1 = operator;
        levels
    }

    /// The level of the operator `name` of `instance`, with that of the arguments of the instance.
    /// An operator that is given by its name has no `args` here.
    fn instance_application(
        &mut self,
        instance: &Expr,
        name: &Arc<str>,
        args: &[Expr],
        locals: &mut Vec<(Arc<str>, Local)>,
    ) -> Levels {
        let mut arg_levels: Vec<Levels> =
            args.iter().map(|arg| self.levels_in(arg, locals)).collect();
        let arguments = arg_levels
            .iter()
            .fold(Levels::CONSTANT, |acc, l| acc.max(*l));
        let Some(instances) = &mut self.instances else {
            return arguments;
        };
        let (alias, given): (_, &[Expr]) = match instance {
            Expr::Var(alias) => (alias, &[]),
            Expr::FnCall(alias, given) => (alias, given),
            _ => return arguments,
        };
        let Some(found) = instances.operator(alias, name) else {
            return arguments;
        };
        if args.is_empty() {
            arg_levels = vec![Levels::CONSTANT; found.0.len()];
        }
        let key = crate::ast::instance_key(alias, name);
        self.global_application(&key, &found, &arg_levels)
            .unwrap_or(arguments)
            .max(self.all_levels(given, locals))
    }

    fn definition(&mut self, name: &Arc<str>) -> Option<Definition> {
        match &mut self.instances {
            Some(instances) => instances.definition_in_run(self.defs, name),
            None => self.defs.get(name).cloned(),
        }
    }

    /// The levels of the operator `name` with the definition `found` applied to `arg_levels`.
    fn global_application(
        &mut self,
        name: &Arc<str>,
        (params, body): &Definition,
        arg_levels: &[Levels],
    ) -> Option<Levels> {
        if params.len() != arg_levels.len() {
            return None;
        }
        let key = (name.clone(), arg_levels.to_vec());
        if let Some(levels) = self.applications.get(&key) {
            return Some(*levels);
        }
        if !self.in_progress.insert(name.clone()) {
            return self.instances.is_none().then_some(Levels::CONSTANT);
        }
        let levels = self.applied_body(params, body, arg_levels, &mut Vec::new());
        self.in_progress.remove(name);
        self.applications.insert(key, levels);
        Some(levels)
    }

    fn applied_body(
        &mut self,
        params: &[Arc<str>],
        body: &Expr,
        arg_levels: &[Levels],
        locals: &mut Vec<(Arc<str>, Local)>,
    ) -> Levels {
        let depth = locals.len();
        locals.extend(
            params
                .iter()
                .cloned()
                .zip(arg_levels.iter().map(|l| Local::Value(*l))),
        );
        let levels = self.levels_in(body, locals);
        locals.truncate(depth);
        levels
    }
}

#[cfg(test)]
mod tests {
    use crate::ast::{Classification, InstanceDefinitions, PropertyPart, classify_property};

    const MODULE: &str = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\n\
        Inc == x < 2 /\\ x' = x + 1 /\\ y' = y\nChanged(v) == v' # v\nEn(a) == ENABLED a\n\
        Ap(F(_)) == F(1)\nP == TRUE\n====";

    fn classify(property: &str) -> Result<Vec<PropertyPart>, String> {
        let module = MODULE.replace("P == TRUE", &format!("P == {property}"));
        let spec = crate::parser::parse(&module).unwrap();
        let (_, body) = spec.definitions.get("P").unwrap();
        classify_property(
            body,
            &spec.vars,
            &spec.definitions,
            &InstanceDefinitions::default(),
            Classification::Syntactic,
        )
    }

    fn kind(property: &str) -> &'static str {
        match classify(property).unwrap().as_slice() {
            [PropertyPart::Invariant(_)] => "invariant",
            [PropertyPart::Liveness(_)] => "liveness",
            other => panic!("{property}: unexpected parts {other:?}"),
        }
    }

    #[test]
    fn always_over_an_action_is_rejected_as_in_sany() {
        for property in [
            "[](x' >= x)",
            "[]Changed(x)",
            "[](UNCHANGED y)",
            "[]({x' : z \\in {1}} = {x})",
        ] {
            let error = classify(property).unwrap_err();
            assert!(
                error.contains("not of the form [A]_v"),
                "{property}: {error}"
            );
        }
    }

    #[test]
    fn always_is_an_invariant_only_at_the_level_bound_of_a_state() {
        assert_eq!(kind("[](LET a == Inc IN ENABLED a)"), "liveness");
        assert_eq!(kind("[]En(Inc)"), "liveness");
        assert_eq!(kind("[](LET G(A) == ENABLED A IN G(Inc))"), "liveness");
        assert_eq!(kind("[](LET F(v) == v' = v IN x < 2)"), "liveness");
        assert_eq!(kind("[](ENABLED Inc)"), "invariant");
        assert_eq!(kind("[](ENABLED (LET a == Inc IN a))"), "invariant");
        assert_eq!(kind("[](LET a == ENABLED Inc IN a)"), "invariant");
        assert_eq!(kind("[](LET a == x + 1 IN a < 3)"), "invariant");
    }

    #[test]
    fn a_recursive_operator_of_a_let_has_the_level_of_the_rest_of_its_body() {
        let recursive = |step: &str, formula: &str| {
            format!(
                "LET RECURSIVE q(_) q(a) == IF a = 0 THEN 0 ELSE q(a - 1) + {step} IN [](q(x) = {formula})"
            )
        };
        assert_eq!(kind(&recursive("1", "x")), "invariant");
        assert_eq!(kind(&recursive("q(x)", "x")), "invariant");
        assert!(classify(&recursive("x'", "x")).is_err());
        assert_eq!(
            kind(
                "LET RECURSIVE q(_), r(_) q(a) == IF a = 0 THEN 0 ELSE r(a - 1) \
                 r(a) == IF a = 0 THEN 1 ELSE q(a - 1) IN [](q(x) < 2)"
            ),
            "invariant"
        );
        assert_eq!(
            kind(
                "LET RECURSIVE q(_) q(a) == IF a = 0 THEN 0 ELSE Ap(q) \
                 IN [](Ap(q) = 0)"
            ),
            "invariant"
        );
    }

    #[test]
    fn an_instance_operator_is_taken_at_the_level_of_its_arguments() {
        let spec = crate::parser::parse(
            "---- MODULE U ----\nVARIABLES x\nI == INSTANCE M\nP == []I!CanInc\n====",
        )
        .unwrap();
        let (_, body) = spec.definitions.get("P").unwrap();
        let parts = classify_property(
            body,
            &spec.vars,
            &spec.definitions,
            &InstanceDefinitions::default(),
            Classification::Syntactic,
        )
        .unwrap();
        assert!(matches!(parts.as_slice(), [PropertyPart::Invariant(_)]));
    }
}
