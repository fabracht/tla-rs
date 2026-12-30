use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::RangeInclusive;
use std::sync::Arc;

use super::Definitions;
use super::infinite_sets::holds_infinite;
use crate::ast::{Env, Expr, OLD_VALUE, TlcExtOperator, Value};
use crate::checker::format_value;

/// How tightly the outermost operator of an expression binds, as far as
/// [`format_expr_brief`] needs it to place parentheses.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Binding {
    Connective,
    Relation,
    Operator,
    Closed,
}

fn binding(expr: &Expr) -> Binding {
    match expr {
        Expr::And(..)
        | Expr::Or(..)
        | Expr::Implies(..)
        | Expr::Equiv(..)
        | Expr::LeadsTo(..)
        | Expr::Forall(..)
        | Expr::Exists(..)
        | Expr::If(..) => Binding::Connective,
        Expr::Not(_)
        | Expr::Eq(..)
        | Expr::Neq(..)
        | Expr::Lt(..)
        | Expr::Le(..)
        | Expr::Gt(..)
        | Expr::Ge(..)
        | Expr::In(..)
        | Expr::NotIn(..)
        | Expr::Subset(..) => Binding::Relation,
        Expr::Add(..)
        | Expr::Sub(..)
        | Expr::Mul(..)
        | Expr::Div(..)
        | Expr::Mod(..)
        | Expr::Exp(..)
        | Expr::Neg(_)
        | Expr::SetRange(..)
        | Expr::Union(..)
        | Expr::Intersect(..)
        | Expr::SetMinus(..)
        | Expr::Cartesian(_)
        | Expr::Powerset(_)
        | Expr::BigUnion(_)
        | Expr::Domain(_)
        | Expr::CustomOp(..)
        | Expr::Concat(..) => Binding::Operator,
        _ => Binding::Closed,
    }
}

pub(crate) fn format_expr_brief(expr: &Expr) -> String {
    let written = crate::substitution::InstanceAbstraction::written_variable;
    let grouped = |part: &Expr, outer: Binding| match binding(part) > outer {
        true => format_expr_brief(part),
        false => format!("({})", format_expr_brief(part)),
    };
    let infix = |l: &Expr, operator: &str, r: &Expr| {
        let outer = binding(expr);
        let repeated =
            std::mem::discriminant(l) == std::mem::discriminant(expr) && outer != Binding::Relation;
        let left = match repeated {
            true => format_expr_brief(l),
            false => grouped(l, outer),
        };
        format!("{left} {operator} {}", grouped(r, outer))
    };
    let prefix =
        |operator: &str, part: &Expr| format!("{operator}{}", grouped(part, binding(expr)));
    let list = |parts: &[Expr]| {
        let parts: Vec<String> = parts.iter().map(format_expr_brief).collect();
        parts.join(", ")
    };
    match expr {
        Expr::Lit(Value::Bool(true)) => "TRUE".to_string(),
        Expr::Lit(Value::Bool(false)) => "FALSE".to_string(),
        Expr::Lit(Value::Int(n)) => n.to_string(),
        Expr::Lit(Value::Str(s)) => crate::ast::quote_string(s),
        Expr::Lit(v) => format_value(v),
        Expr::Var(name) => written(name).into_owned(),
        Expr::Prime(name) => format!("{}'", written(name)),
        Expr::Eq(l, r) => infix(l, "=", r),
        Expr::Neq(l, r) => infix(l, "#", r),
        Expr::Lt(l, r) => infix(l, "<", r),
        Expr::Le(l, r) => infix(l, "<=", r),
        Expr::Gt(l, r) => infix(l, ">", r),
        Expr::Ge(l, r) => infix(l, ">=", r),
        Expr::In(l, r) => infix(l, "\\in", r),
        Expr::NotIn(l, r) => infix(l, "\\notin", r),
        Expr::Subset(l, r) => infix(l, "\\subseteq", r),
        Expr::And(l, r) if matches!(**l, Expr::MatchesTuple(..)) => format_expr_brief(r),
        Expr::And(l, r) => infix(l, "/\\", r),
        Expr::Or(l, r) => infix(l, "\\/", r),
        Expr::Implies(l, r) => infix(l, "=>", r),
        Expr::Equiv(l, r) => infix(l, "<=>", r),
        Expr::Not(e) => format!("~{}", grouped(e, Binding::Operator)),
        Expr::Add(l, r) => infix(l, "+", r),
        Expr::Sub(l, r) => infix(l, "-", r),
        Expr::Mul(l, r) => infix(l, "*", r),
        Expr::Div(l, r) => infix(l, "\\div", r),
        Expr::Mod(l, r) => infix(l, "%", r),
        Expr::Exp(l, r) => format!(
            "{}^{}",
            grouped(l, Binding::Operator),
            grouped(r, Binding::Operator)
        ),
        Expr::Neg(e) => prefix("-", e),
        Expr::SetRange(l, r) => format!(
            "{}..{}",
            grouped(l, Binding::Operator),
            grouped(r, Binding::Operator)
        ),
        Expr::Union(l, r) => infix(l, "\\cup", r),
        Expr::Intersect(l, r) => infix(l, "\\cap", r),
        Expr::SetMinus(l, r) => infix(l, "\\", r),
        Expr::Concat(l, r) => infix(l, "\\o", r),
        Expr::Cartesian(sets) => {
            let sets: Vec<String> = sets
                .iter()
                .map(|set| grouped(set, Binding::Operator))
                .collect();
            sets.join(" \\X ")
        }
        Expr::Powerset(set) => prefix("SUBSET ", set),
        Expr::BigUnion(sets) => prefix("UNION ", sets),
        Expr::Domain(function) => prefix("DOMAIN ", function),
        Expr::Cardinality(set) => format!("Cardinality({})", format_expr_brief(set)),
        Expr::IsFiniteSet(set) => format!("IsFiniteSet({})", format_expr_brief(set)),
        Expr::SeqSet(set) => format!("Seq({})", format_expr_brief(set)),
        Expr::Len(sequence) => format!("Len({})", format_expr_brief(sequence)),
        Expr::Head(sequence) => format!("Head({})", format_expr_brief(sequence)),
        Expr::Tail(sequence) => format!("Tail({})", format_expr_brief(sequence)),
        Expr::SetEnum(elements) => format!("{{{}}}", list(elements)),
        Expr::TupleLit(elements) => format!("<<{}>>", list(elements)),
        Expr::FunctionSet(domain, codomain) => format!(
            "[{} -> {}]",
            format_expr_brief(domain),
            format_expr_brief(codomain)
        ),
        Expr::SetFilter(_, d, p) if matches!(**p, Expr::MatchesTuple(..)) => format_expr_brief(d),
        Expr::SetFilter(v, d, p) => format!(
            "{{{} \\in {} : {}}}",
            written(v),
            format_expr_brief(d),
            format_expr_brief(p)
        ),
        Expr::SetMap(v, d, e) => format!(
            "{{{} : {} \\in {}}}",
            format_expr_brief(e),
            written(v),
            format_expr_brief(d)
        ),
        Expr::FnCall(name, args) if args.is_empty() => written(name).into_owned(),
        Expr::FnCall(name, args) => format!("{}({})", written(name), list(args)),
        Expr::FnApp(f, arg) => format!(
            "{}[{}]",
            grouped(f, Binding::Operator),
            format_expr_brief(arg)
        ),
        Expr::TupleAccess(tuple, index) => {
            format!("{}[{}]", grouped(tuple, Binding::Operator), index + 1)
        }
        Expr::RecordAccess(record, field) => {
            format!("{}.{field}", grouped(record, Binding::Operator))
        }
        Expr::Forall(v, d, b) => format!(
            "\\A {} \\in {}: {}",
            written(v),
            format_expr_brief(d),
            format_expr_brief(b)
        ),
        Expr::Exists(v, d, b) => format!(
            "\\E {} \\in {}: {}",
            written(v),
            format_expr_brief(d),
            format_expr_brief(b)
        ),
        Expr::LeadsTo(l, r) => format!("{} ~> {}", format_operand(l), format_operand(r)),
        Expr::Always(e) => format!("[]{}", format_operand(e)),
        Expr::Eventually(e) => format!("<>{}", format_operand(e)),
        Expr::EnabledOp(e) => format!("ENABLED {}", format_operand(e)),
        Expr::BoxAction(a, v) => format!("[{}]_{}", format_expr_brief(a), format_operand(v)),
        Expr::DiamondAction(a, v) => {
            format!("<<{}>>_{}", format_expr_brief(a), format_operand(v))
        }
        Expr::WeakFairness(v, a) => {
            format!("WF_{}({})", format_operand(v), format_expr_brief(a))
        }
        Expr::StrongFairness(v, a) => {
            format!("SF_{}({})", format_operand(v), format_expr_brief(a))
        }
        Expr::LabeledAction(name, _) => name.to_string(),
        Expr::ReplacedConstant(name, _) => crate::ast::written_name(name).into_owned(),
        Expr::RandomConstant(_, _, body) => format_expr_brief(body),
        Expr::If(c, t, e) => format!(
            "IF {} THEN {} ELSE {}",
            format_expr_brief(c),
            format_expr_brief(t),
            format_expr_brief(e)
        ),
        Expr::Case(branches) => {
            let branches: Vec<_> = branches
                .iter()
                .map(|(guard, value)| {
                    format!("{} -> {}", format_operand(guard), format_operand(value))
                })
                .collect();
            format!("CASE {}", branches.join(" [] "))
        }
        Expr::TLCGet(e) => format!("TLCGet({})", format_expr_brief(e)),
        Expr::CustomOp(name, l, r) => {
            format!(
                "{} {} {}",
                grouped(l, Binding::Operator),
                crate::ast::operator_display(name),
                grouped(r, Binding::Operator)
            )
        }
        _ => "(complex)".to_string(),
    }
}

/// [`format_expr_brief`] for the operand of a `!`, with a record and the `LET`s it starts with,
/// apart from those of the parameters of a call that give one the argument of its own name.
pub(super) fn format_selected(expr: &Expr) -> String {
    match expr {
        Expr::Let(name, binding, body) => {
            let name = crate::ast::written_name(name);
            let binding = format_expr_brief(binding);
            match binding == name {
                true => format_selected(body),
                false => format!("LET {name} == {binding} IN {}", format_selected(body)),
            }
        }
        Expr::RecordLit(fields) => {
            let fields: Vec<String> = fields
                .iter()
                .map(|(name, value)| format!("{name} |-> {}", format_expr_brief(value)))
                .collect();
            format!("[{}]", fields.join(", "))
        }
        _ => format_expr_brief(expr),
    }
}

/// `expr` as an operand, in parentheses when it is itself an infix or open-ended form.
fn format_operand(expr: &Expr) -> String {
    let formatted = format_expr_brief(expr);
    match expr {
        Expr::Var(_)
        | Expr::Lit(_)
        | Expr::Prime(_)
        | Expr::FnCall(..)
        | Expr::FnApp(..)
        | Expr::Always(_)
        | Expr::Eventually(_)
        | Expr::BoxAction(..)
        | Expr::DiamondAction(..)
        | Expr::WeakFairness(..)
        | Expr::StrongFairness(..)
        | Expr::LabeledAction(..)
        | Expr::ReplacedConstant(..)
        | Expr::RandomConstant(..)
        | Expr::SetEnum(_)
        | Expr::TupleLit(_)
        | Expr::SeqSet(_)
        | Expr::TLCGet(_) => formatted,
        _ if formatted == "(complex)" => formatted,
        _ => format!("({formatted})"),
    }
}

/// A `LET` binding that is a definition rather than a value: an operator with
/// parameters, or a function `f[x \in S] == e`, which may call itself and so is
/// registered as a definition for its body to find it.
pub(crate) fn let_definition(binding: &Expr) -> Option<(Vec<Arc<str>>, &Expr)> {
    match binding {
        Expr::FnDef(..) => Some((Vec::new(), binding)),
        _ => parameterized_let_op(binding),
    }
}

/// A parameterized `LET F(p1, ..) == body` operator, which the parser encodes as
/// `Let("_params", TupleLit([p1, ..]), body)`. Returns its parameter names and
/// body so a caller can register it as a definition; `None` for a plain LET value.
pub(crate) fn parameterized_let_op(binding: &Expr) -> Option<(Vec<Arc<str>>, &Expr)> {
    if let Expr::Let(marker, params_tuple, body) = binding
        && marker.as_ref() == "_params"
        && let Expr::TupleLit(param_exprs) = params_tuple.as_ref()
    {
        let params: Option<Vec<Arc<str>>> = param_exprs
            .iter()
            .map(|e| match e {
                Expr::Var(n) => Some(n.clone()),
                _ => None,
            })
            .collect();
        return params.map(|p| (p, body.as_ref()));
    }
    None
}

fn match_def_body(expr: &Expr, defs: &Definitions) -> Option<Arc<str>> {
    for (name, (params, body)) in defs {
        if params.is_empty() && body.as_ref() == expr {
            return Some(crate::ast::written_name(name).into());
        }
    }
    None
}

pub(crate) fn infer_action_name(expr: &Expr, defs: &Definitions) -> Option<Arc<str>> {
    match expr {
        Expr::LabeledAction(label, _) => Some(label.clone()),
        Expr::Var(name) | Expr::FnCall(name, _) => Some(crate::ast::written_name(name).into()),
        Expr::Let(_, _, _) => infer_name_from_let_chain(expr, expr, defs),
        Expr::Exists(_, _, body) => {
            infer_action_name(body, defs).or_else(|| match_def_body(expr, defs))
        }
        Expr::DiamondAction(action, _) => {
            infer_action_name(action, defs).or_else(|| match_def_body(expr, defs))
        }
        _ => match crate::ast::checked_item(expr) {
            Some(item @ Expr::Let(_, _, _)) => infer_name_from_let_chain(item, expr, defs),
            Some(item @ (Expr::Var(_) | Expr::FnCall(_, _))) => infer_action_name(item, defs),
            Some(item) => match_def_body(expr, defs).or_else(|| infer_action_name(item, defs)),
            None => match_def_body(expr, defs),
        },
    }
}

/// The name of the step `expr`, which starts with a `LET`. A definition holds it as `written`.
fn infer_name_from_let_chain(expr: &Expr, written: &Expr, defs: &Definitions) -> Option<Arc<str>> {
    let called = called_operator(expr, |arities, depth, body| {
        let body = if depth == 0 { written } else { body };
        defs.iter()
            .find(|(_, (params, defined))| {
                arities.contains(&params.len()) && defined.as_ref() == body
            })
            .map(|(name, _)| crate::ast::written_name(name).into())
    });
    called.or_else(|| infer_action_name(let_chain(expr).last()?, defs))
}

/// `expr` and the body of each `LET` that it starts with, the outermost first.
fn let_chain(expr: &Expr) -> Vec<&Expr> {
    let mut bodies = vec![expr];
    let mut inner = expr;
    while let Expr::Let(_, _, body) = inner {
        bodies.push(body);
        inner = body;
    }
    bodies
}

/// The operator that the action `expr` is a call of. The parser writes a call as one `LET`
/// for each parameter around the operator's body, which can start with `LET`s of its own.
/// `defined_as` gives an operator with a number of parameters in the range and the body
/// that is inside so many of these `LET`s. The outermost call with arguments counts, or
/// else the innermost definition. A disjunction or `\\E` that is not the whole body of an
/// operator called has none: its parts have names of their own.
pub(crate) fn called_operator(
    expr: &Expr,
    defined_as: impl Fn(RangeInclusive<usize>, usize, &Expr) -> Option<Arc<str>>,
) -> Option<Arc<str>> {
    let bodies = let_chain(expr);
    let last = bodies.len() - 1;
    if matches!(bodies[last], Expr::Or(..) | Expr::Exists(..)) {
        return defined_as(1..=last, last, bodies[last]);
    }
    let inside = || bodies.iter().enumerate();
    inside()
        .find_map(|(depth, body)| defined_as(1..=depth, depth, body))
        .or_else(|| {
            inside()
                .rev()
                .find_map(|(depth, body)| defined_as(0..=0, depth, body))
        })
}

/// `\\E x \\in S : A \\/ B` is `(\\E x \\in S : A) \\/ (\\E x \\in S : B)`. Splitting it
/// keeps each branch's own action label instead of attributing every
/// transition to the enclosing definition.
fn distribute_exists(expr: &Expr, defs: &Definitions) -> Option<Vec<(Expr, Option<Arc<str>>)>> {
    let Expr::Exists(var, domain, body) = expr else {
        return None;
    };
    let branches = collect_disjuncts_with_labels(body, defs);
    if branches.len() < 2 || branches.iter().all(|(_, label)| label.is_none()) {
        return None;
    }
    Some(
        branches
            .into_iter()
            .map(|(branch, label)| {
                let quantified =
                    Expr::Exists(var.clone(), domain.clone(), Box::new(branch.into_owned()));
                (quantified, label)
            })
            .collect(),
    )
}

/// The disjuncts of the labelled action `label :: action`, each with its innermost
/// label: `a :: A \/ b :: B` is `a :: (A \/ (b :: B))`, whose steps are named `a`
/// and `b`. The action stays whole when no other label is on one of its disjuncts.
fn labelled_disjuncts<'a>(
    label: &Arc<str>,
    action: &'a Expr,
) -> Vec<(Cow<'a, Expr>, Option<Arc<str>>)> {
    match action {
        Expr::LabeledAction(inner, labelled) => labelled_disjuncts(inner, labelled),
        Expr::Or(left, right) if labels_a_disjunct(action) => labelled_disjuncts(label, left)
            .into_iter()
            .chain(labelled_disjuncts(label, right))
            .collect(),
        Expr::Exists(var, domain, body) if labels_a_disjunct(body) => {
            labelled_disjuncts(label, body)
                .into_iter()
                .map(|(branch, branch_label)| {
                    let quantified =
                        Expr::Exists(var.clone(), domain.clone(), Box::new(branch.into_owned()));
                    (Cow::Owned(quantified), branch_label)
                })
                .collect()
        }
        _ => vec![(Cow::Borrowed(action), Some(label.clone()))],
    }
}

fn labels_a_disjunct(action: &Expr) -> bool {
    match action {
        Expr::LabeledAction(_, _) => true,
        Expr::Or(left, right) => labels_a_disjunct(left) || labels_a_disjunct(right),
        Expr::Exists(_, _, body) => labels_a_disjunct(body),
        _ => false,
    }
}

pub(crate) fn collect_disjuncts_with_labels<'a>(
    expr: &'a Expr,
    defs: &Definitions,
) -> Vec<(Cow<'a, Expr>, Option<Arc<str>>)> {
    match expr {
        Expr::Or(l, r) => {
            let mut result = collect_disjuncts_with_labels(l, defs);
            result.extend(collect_disjuncts_with_labels(r, defs));
            result
        }
        Expr::LabeledAction(label, action) => labelled_disjuncts(label, action),
        Expr::Exists(_, _, _) => match distribute_exists(expr, defs) {
            Some(branches) => branches
                .into_iter()
                .map(|(branch, label)| (Cow::Owned(branch), label))
                .collect(),
            None => vec![(Cow::Borrowed(expr), infer_action_name(expr, defs))],
        },
        Expr::Let(_, _, _) => {
            let label = infer_name_from_let_chain(expr, expr, defs);
            vec![(Cow::Borrowed(expr), label)]
        }
        _ => vec![(Cow::Borrowed(expr), infer_action_name(expr, defs))],
    }
}

/// How [`refers_through_defs`] treats a call to an operator defined by an enclosing
/// parameterized `LET`: as an unknown operator (`Opaque`, the conservative reading
/// the state generator relies on), or by examining the operator's body at the call
/// (`Resolved`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LetScope {
    Opaque,
    Resolved,
}

/// How [`refers_through_defs`] walks: how it treats `LET` operators, whether a
/// call it cannot resolve (an operator outside the definitions, such as one the
/// evaluator provides by name, or an unresolved instance) counts as a match, and
/// whether it skips the action under `ENABLED`. An unresolved call must count for
/// checks where a missed match is unsafe (primes, state, temporal operators), and
/// must not for checks that reject what they match. Skipping `ENABLED` suits a
/// check for primes free in a formula: `ENABLED A` binds the primes of `A`. That
/// walk substitutes operator arguments and `LET` definitions into the expressions
/// using them, so an action passed to `ENABLED` through either is skipped too; the
/// arguments of a recursive call are walked as they are. A name passed to
/// a built-in operator that applies it, such as `SelectSeq`, counts as one that is called:
/// when it is no definition it is an operator parameter, or a name that the walk does not
/// know. The checks that reject what they match walk the actual argument where the
/// operator is called, and the prime check, which also reads an operator's body apart
/// from its calls, counts each such name. With `skips_deferred`, a deferred argument's definition
/// ([`is_deferred_definition`]) is not entered: it was walked when it was made, and
/// holds no prime and no call of a definition other than an earlier deferred one, so
/// walking it again only repeats work. Without `follows_definitions`, `expr` is
/// walked as written: no name or call is resolved, an instance's included.
#[derive(Debug, Clone, Copy)]
struct Walk {
    lets: LetScope,
    unknown_calls_match: bool,
    operator_parameters_match: bool,
    skips_enabled: bool,
    substitutes_operators: bool,
    skips_deferred: bool,
    follows_definitions: bool,
    /// Whether `leaf` answers for the body of an infix operator itself.
    asks_primes: bool,
}

/// The definitions [`refers_through_defs`] is inside on the current path, and the
/// calls it has walked in full without a match. A call is keyed by its name, the
/// operators passed to it, and the definitions it is resolved in, since a `LET`
/// scope adds its own operators: two `LET` operators named alike are different
/// keys. A call or a definition walked in full without a match is not walked again
/// while the definitions it was resolved in are in scope.
#[derive(Default)]
struct Visits {
    path: BTreeSet<Arc<str>>,
    explored: std::collections::BTreeMap<*const Definitions, BTreeSet<Arc<str>>>,
}

impl Visits {
    fn insert(&mut self, name: Arc<str>) -> bool {
        self.path.insert(name)
    }

    /// The visits of a walk that starts here and matches less.
    fn with_other_leaf(&self) -> Self {
        Self {
            path: self.path.clone(),
            explored: std::collections::BTreeMap::new(),
        }
    }

    fn remove(&mut self, name: &Arc<str>) -> bool {
        self.path.remove(name)
    }

    fn contains(&self, name: &Arc<str>) -> bool {
        self.path.contains(name)
    }

    fn explored(&self, defs: &Definitions, key: &Arc<str>) -> bool {
        self.explored
            .get(&std::ptr::from_ref(defs))
            .is_some_and(|keys| keys.contains(key))
    }

    fn mark_explored(&mut self, defs: &Definitions, key: Arc<str>) {
        self.explored
            .entry(std::ptr::from_ref(defs))
            .or_default()
            .insert(key);
    }

    fn leave_scope(&mut self, defs: &Definitions) {
        self.explored.remove(&std::ptr::from_ref(defs));
    }
}

const DEFERRED_MARK: &str = "$deferred";

/// The base of the name of the definition holding the deferred argument of
/// `param`.
pub(crate) fn deferred_definition_base(param: &str) -> Arc<str> {
    Arc::from(format!("{param}{DEFERRED_MARK}"))
}

/// Whether `name` is a definition made for a deferred argument.
fn is_deferred_definition(name: &str) -> bool {
    name.contains(DEFERRED_MARK)
}

/// Whether `expr` refers to a primed variable that `ENABLED` does not bind, for a
/// complete set of definitions: it looks into `LET`-defined operators, and an
/// operator still unknown is one the evaluator provides by name, which never refers
/// to a primed variable.
pub(crate) fn contains_free_prime_ref(expr: &Expr, defs: &Definitions) -> bool {
    let mut visited = Visits::default();
    let is_prime = |e: &Expr| matches!(e, Expr::Prime(_) | Expr::Unchanged(_));
    refers_through_defs(
        expr,
        defs,
        &mut visited,
        &is_prime,
        Walk {
            substitutes_operators: true,
            lets: LetScope::Resolved,
            unknown_calls_match: false,
            operator_parameters_match: false,
            skips_enabled: true,
            skips_deferred: false,
            follows_definitions: true,
            asks_primes: false,
        },
    )
}

/// Whether `expr`, passed as an argument or bound by a `LET`, is an operator rather
/// than a value: a `LAMBDA`, an operator of an `INSTANCE`, or the name of an
/// operator with parameters that no value in `env` shadows. It is substituted where
/// it is used, never evaluated.
pub(crate) fn is_operator_reference(
    expr: &Expr,
    env: &crate::ast::Env,
    defs: &Definitions,
) -> bool {
    match expr {
        Expr::Lambda(_, _) => true,
        Expr::QualifiedCall(_, _, args) => args.is_empty(),
        Expr::Var(name) => {
            !env.contains_key(name) && defs.get(name).is_some_and(|(params, _)| !params.is_empty())
        }
        _ => false,
    }
}

/// `binding`, when it is an operator with parameters bound to `name` that an instance a `LET`
/// of `body` declares can read, as the binding of a `LET` operator `name(...)`: such an
/// instance calls it by its name, and an operator put in place of the name in `body` does not
/// reach it.
pub(crate) fn operator_read_by_instance(
    name: &str,
    binding: &Expr,
    body: &Expr,
    env: &crate::ast::Env,
    defs: &Definitions,
) -> Option<Expr> {
    if !crate::substitution::is_read_by_instance(name, body)
        || !is_operator_reference(binding, env, defs)
    {
        return None;
    }
    let arity = match binding {
        Expr::Var(operator) => defs.get(operator)?.0.len(),
        Expr::QualifiedCall(instance, op, _) => instance_operator(instance, op)?.1.0.len(),
        _ => 0,
    };
    let params: Vec<Arc<str>> = (0..arity)
        .map(|index| format!("arg${index}").into())
        .collect();
    let args = params.iter().cloned().map(Expr::Var).collect();
    let call = match binding {
        Expr::Lambda(..) => return Some(crate::substitution::let_binding(binding)),
        _ if params.is_empty() => return None,
        Expr::Var(operator) => Expr::FnCall(operator.clone(), args),
        Expr::QualifiedCall(instance, op, _) => {
            Expr::QualifiedCall(instance.clone(), op.clone(), args)
        }
        _ => return None,
    };
    Some(crate::substitution::let_binding(&Expr::Lambda(
        params,
        Box::new(call),
    )))
}

/// Whether an argument of a qualified call `I!Op(args)` is an operator, which
/// the callee applies and which is put in place of its parameter: a `LAMBDA`, the
/// name of an operator with parameters that no value in `env` shadows, or an
/// instance's operator with parameters (`I!Inc`, `I!J!Inc`). An instance's
/// operator without parameters (`K!Big`) is a value, evaluated once.
pub(crate) fn instance_call_passes_operator(
    args: &[Expr],
    env: &crate::ast::Env,
    defs: &Definitions,
) -> bool {
    args.iter().any(|arg| match arg {
        Expr::QualifiedCall(instance, op, instance_args) if instance_args.is_empty() => {
            instance_operator_takes_parameters(instance, op)
        }
        other => is_operator_reference(other, env, defs),
    })
}

/// The error for a call in `text`, as written in `module`, with an argument that is an operator
/// with parameters of a parameterized instance (`P(3)!Inc`, `P(3)!J!Inc`): SANY rejects it, as
/// the instance an operator argument is selected from takes no arguments. The evaluator makes
/// such arguments itself in the definitions of a parameterized instance.
#[cfg(not(target_arch = "wasm32"))]
fn rejected_operator_argument(text: &Expr, module: Option<&Arc<str>>) -> Option<String> {
    let takes_parameters = |instance: &Expr, op: &Arc<str>| {
        instances_meant(instance, module)
            .iter()
            .any(|instance| instance_operator_takes_parameters(instance, op))
    };
    let found = RefCell::new(None);
    visit_subexpressions(text, &|part| {
        let Expr::QualifiedCall(_, _, args) = part else {
            return false;
        };
        let rejected = args.iter().find_map(|arg| match arg {
            Expr::QualifiedCall(instance, op, given) if given.is_empty() => {
                match instance.as_ref() {
                    Expr::FnCall(name, _) if takes_parameters(instance, op) => {
                        Some((crate::ast::instance_display(name), op))
                    }
                    _ => None,
                }
            }
            _ => None,
        });
        *found.borrow_mut() = rejected.map(|(alias, op)| {
            format!(
                "the operator {alias}(...)!{op} of a parameterized instance cannot be passed as \
                 an operator argument: SANY allows no arguments on `{alias}` here"
            )
        });
        found.borrow().is_some()
    });
    found.into_inner()
}

/// [`rejected_operator_argument`] for `texts` and the definitions of the instances of the run.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn rejected_argument_of_run<'a>(
    texts: impl IntoIterator<Item = &'a Expr>,
) -> Option<String> {
    texts
        .into_iter()
        .find_map(|text| rejected_operator_argument(text, None))
        .or_else(|| {
            super::global_state::definitions_of_instances()
                .iter()
                .find_map(|(module, body)| rejected_operator_argument(body, module.as_ref()))
        })
}

/// Whether the operator `op` of the instance `I` or `P(args)` takes parameters.
fn instance_operator_takes_parameters(instance: &Expr, op: &Arc<str>) -> bool {
    use super::global_state::{PARAMETERIZED_INSTANCES, RESOLVED_INSTANCES};
    match instance {
        Expr::Var(name) => RESOLVED_INSTANCES.with(|instances| {
            instances
                .borrow()
                .get(name)
                .and_then(|instance_defs| instance_defs.get(op))
                .is_some_and(|(params, _)| !params.is_empty())
        }),
        Expr::FnCall(name, _) => PARAMETERIZED_INSTANCES.with(|instances| {
            instances
                .borrow()
                .get(name)
                .and_then(|parameterized| {
                    parameterized
                        .module_defs
                        .get(&crate::ast::instance_key(name, op))
                })
                .is_some_and(|(params, _)| !params.is_empty())
        }),
        _ => false,
    }
}

/// Whether `expr` holds an `ENABLED` or a fairness condition, which checking reads
/// through `ENABLED`, as written: in the bodies of its `LET` operators too, and of
/// the instance operators it calls.
pub(crate) fn mentions_enabled(expr: &Expr) -> bool {
    let mut visited = Visits::default();
    refers_through_defs(
        expr,
        &Definitions::new(),
        &mut visited,
        &|e| {
            matches!(
                e,
                Expr::EnabledOp(_)
                    | Expr::InstanceEnabled(..)
                    | Expr::WeakFairness(..)
                    | Expr::StrongFairness(..)
            )
        },
        Walk {
            substitutes_operators: false,
            lets: LetScope::Opaque,
            unknown_calls_match: false,
            operator_parameters_match: false,
            skips_enabled: false,
            skips_deferred: false,
            follows_definitions: true,
            asks_primes: false,
        },
    )
}

/// Whether `expr` holds an `ENABLED`, as written: priming it must then evaluate
/// the whole expression in the next state rather than prime its parts, since an
/// `ENABLED` reads the state it is evaluated in.
pub(crate) fn contains_enabled(expr: &Expr) -> bool {
    let mut visited = Visits::default();
    let is_enabled = |e: &Expr| matches!(e, Expr::EnabledOp(_) | Expr::InstanceEnabled(..));
    refers_through_defs(
        expr,
        &Definitions::new(),
        &mut visited,
        &is_enabled,
        Walk {
            substitutes_operators: true,
            lets: LetScope::Opaque,
            unknown_calls_match: false,
            operator_parameters_match: false,
            skips_enabled: false,
            skips_deferred: false,
            follows_definitions: true,
            asks_primes: false,
        },
    )
}

/// Whether `expr`, or a definition it uses, primes a variable. What is found for the
/// body of an infix operator is remembered ([`infix_primes`]).
pub(crate) fn contains_prime_ref(expr: &Expr, defs: &Definitions) -> bool {
    let mut visited = Visits::default();
    let is_prime = |e: &Expr| match e {
        Expr::Prime(_) | Expr::Unchanged(_) => true,
        Expr::CustomOp(name, ..) => infix_primes(name, defs),
        _ => false,
    };
    refers_through_defs(
        expr,
        defs,
        &mut visited,
        &is_prime,
        Walk {
            substitutes_operators: true,
            lets: LetScope::Opaque,
            unknown_calls_match: true,
            operator_parameters_match: true,
            skips_enabled: false,
            skips_deferred: true,
            follows_definitions: true,
            asks_primes: true,
        },
    )
}

#[derive(Default)]
struct PrimingInfix {
    known: HashMap<usize, (Arc<Expr>, bool)>,
    walking: Vec<usize>,
    met_walking: bool,
}

thread_local! {
    static PRIMING_INFIX: RefCell<PrimingInfix> = RefCell::new(PrimingInfix::default());
}

/// Whether the infix operator `name` primes a variable in its body. Remembered
/// per body, as in [`operator_primes_parameter`]. An operator that reaches itself through a recursive one adds
/// nothing where it is met again, and a negative answer that relied on this for an
/// operator still being walked is not remembered.
fn infix_primes(name: &Arc<str>, defs: &Definitions) -> bool {
    let Some(definition) = definition(defs, name) else {
        return true;
    };
    let body = &definition.1;
    let key = Arc::as_ptr(body) as usize;
    let known = PRIMING_INFIX.with(|state| {
        let mut state = state.borrow_mut();
        if let Some((_, primes)) = state.known.get(&key) {
            return Some(*primes);
        }
        if state.walking.contains(&key) {
            state.met_walking = true;
            return Some(false);
        }
        state.walking.push(key);
        None
    });
    if let Some(primes) = known {
        return primes;
    }
    let primes = contains_prime_ref(body, defs);
    PRIMING_INFIX.with(|state| {
        let mut state = state.borrow_mut();
        state.walking.pop();
        if state.walking.is_empty() {
            state.met_walking = false;
        }
        if primes || !state.met_walking {
            if state.known.len() >= PRIMED_PARAMETERS_CAPACITY {
                state.known.clear();
            }
            state.known.insert(key, (body.clone(), primes));
        }
    });
    primes
}

/// Whether the text of `expr` or of a definition it uses primes something, where
/// [`contains_prime_ref`] also counts each operator it cannot look into.
pub(crate) fn holds_prime(expr: &Expr, defs: &Definitions) -> bool {
    refers_through_defs(
        expr,
        defs,
        &mut Visits::default(),
        &|part| matches!(part, Expr::Prime(_) | Expr::Unchanged(_)),
        Walk {
            substitutes_operators: false,
            lets: LetScope::Opaque,
            unknown_calls_match: false,
            operator_parameters_match: false,
            skips_enabled: false,
            skips_deferred: true,
            follows_definitions: true,
            asks_primes: false,
        },
    )
}

/// Whether `body` primes one of `params`: it applies `'` or `UNCHANGED` to one,
/// uses one in the subscript of `[A]_v` or `<<A>>_v` (which primes `v`),
/// evaluates a call that mentions one in the next state (`Op(p)'`), or passes one
/// to an operator that primes the corresponding parameter. Priming a parameter
/// primes its argument expression, so such an operator is called by substitution:
/// a value bound to the parameter has lost the expression to prime.
pub(crate) fn primes_parameter(body: &Expr, params: &[Arc<str>], defs: &Definitions) -> bool {
    PrimeSearch::new(defs, false).finds(body, params)
}

/// [`primes_parameter`] with the instances of the run known: one of `params`
/// also reaches what a step may prime when `body` passes it to a parameterized
/// instance (`P(p)!Step`, whose parameters its substitutions and definitions
/// may prime), to a parameter of an instance operator that reaches it
/// (`I!Inc(p)` with `Inc(a) == a' = a + 1`), or binds a `LET` name to an
/// expression of it that reaches it. Such a parameter is substituted by its
/// argument; one that reaches nothing primed is bound to the argument's value
/// (`I!Has(Cardinality(a), i)` with `Has(n, i) == i <= n`).
pub(crate) fn reaches_primed(body: &Expr, params: &[Arc<str>], defs: &Definitions) -> bool {
    PrimeSearch::new(defs, true).finds(body, params)
}

/// Whether a `LET` binding `name` to `binding` in `body` must be substituted
/// rather than bound to the value of `binding`: the run has instances, `binding`
/// may read a state variable and `body` lets `name` reach what a step may prime
/// ([`reaches_primed`]).
pub(crate) fn let_reaches_primed(
    name: &Arc<str>,
    binding: &Expr,
    body: &Expr,
    defs: &Definitions,
) -> bool {
    let reads_state = || {
        super::global_state::with_state_vars_in_scope(|vars| match vars {
            Some(vars) => references_state(binding, vars, defs),
            None => true,
        })
    };
    let search = || reaches_primed(body, std::slice::from_ref(name), defs);
    super::global_state::instances_loaded()
        && match super::expansions::part_of(body, defs) {
            Some(part) => part.reaches_primed(name, search) && reads_state(),
            None => reads_state() && search(),
        }
}

/// Per operator body (by address): the body, the parameters it was checked for,
/// and whether it primes one of them.
type PrimedParameters = HashMap<usize, (Arc<Expr>, Vec<Arc<str>>, bool)>;

thread_local! {
    static PRIMED_PARAMETERS: RefCell<PrimedParameters> = RefCell::new(HashMap::new());
}

const PRIMED_PARAMETERS_CAPACITY: usize = 4096;

/// [`reaches_primed`] for an operator called by the evaluator, remembered per
/// body: the entry holds the body, so its address names it until the entry is
/// dropped, and the table is emptied when it reaches its capacity.
pub(crate) fn operator_primes_parameter(
    params: &[Arc<str>],
    body: &Arc<Expr>,
    defs: &Definitions,
) -> bool {
    let key = Arc::as_ptr(body) as usize;
    let known = PRIMED_PARAMETERS.with(|cache| {
        cache
            .borrow()
            .get(&key)
            .filter(|(_, known_params, _)| known_params.as_slice() == params)
            .map(|(_, _, primed)| *primed)
    });
    if let Some(primed) = known {
        return primed;
    }
    let primed = reaches_primed(body, params, defs);
    PRIMED_PARAMETERS.with(|cache| {
        let mut cache = cache.borrow_mut();
        if cache.len() >= PRIMED_PARAMETERS_CAPACITY {
            cache.clear();
        }
        cache.insert(key, (body.clone(), params.to_vec(), primed));
    });
    primed
}

/// Whether `expr` itself is of a form that primes a name in it.
fn is_priming_form(expr: &Expr) -> bool {
    match expr {
        Expr::Let(name, _, _) => name.as_ref() == "$primed",
        Expr::Prime(_) | Expr::Unchanged(_) | Expr::DiamondAction(..) | Expr::BoxAction(..) => true,
        _ => false,
    }
}

/// Per body of a definition (by address): the body, and whether a priming form is in it
/// or in a definition it names.
type PrimingDefinitions = HashMap<usize, (Arc<Expr>, bool)>;

thread_local! {
    static PRIMING_DEFINITIONS: RefCell<PrimingDefinitions> = RefCell::new(HashMap::new());
}

/// Whether a [priming form](is_priming_form) is in `body` or in a definition it names,
/// directly or through others, or one of them calls an operator that is not known here,
/// such as a constant of an instanced module that takes an operator's parameter. Without
/// one `body` primes nothing. The answer for a definition is remembered as in
/// [`operator_primes_parameter`].
fn names_priming_form(body: &Expr, defs: &Definitions) -> bool {
    let visited = VisitedForPriming::default();
    let found = finds_priming_form(&[], body, defs, &visited);
    if !found {
        remember_priming(visited.bodies.into_inner().into_values(), false);
    }
    found
}

/// What one search for a priming form has looked at: bodies of definitions by their address,
/// and the instances whose `WITH` it has read.
#[derive(Default)]
struct VisitedForPriming {
    bodies: RefCell<BTreeMap<usize, Arc<Expr>>>,
    instances: RefCell<BTreeSet<Arc<str>>>,
}

fn remember_priming(bodies: impl Iterator<Item = Arc<Expr>>, primes: bool) {
    PRIMING_DEFINITIONS.with(|cache| {
        let mut cache = cache.borrow_mut();
        for body in bodies {
            if cache.len() >= PRIMED_PARAMETERS_CAPACITY {
                cache.clear();
            }
            cache.insert(place(&body), (body, primes));
        }
    });
}

fn finds_priming_form(
    params: &[Arc<str>],
    body: &Expr,
    defs: &Definitions,
    visited: &VisitedForPriming,
) -> bool {
    let local: RefCell<BTreeSet<Arc<str>>> = RefCell::new(params.iter().cloned().collect());
    let in_definition = |(params, body): Definition| {
        let key = place(&body);
        let known =
            PRIMING_DEFINITIONS.with(|cache| cache.borrow().get(&key).map(|(_, primes)| *primes));
        if let Some(primes) = known {
            return primes;
        }
        if visited
            .bodies
            .borrow_mut()
            .insert(key, body.clone())
            .is_some()
        {
            return false;
        }
        let found = finds_priming_form(&params, &body, defs, visited);
        if found {
            remember_priming(std::iter::once(body), true);
        }
        found
    };
    let in_substitutions = |instance: &Expr| {
        let Some(alias) = instance_alias(instance) else {
            return false;
        };
        visited.instances.borrow_mut().insert(alias.clone())
            && super::global_state::parameterized_instance(alias).is_some_and(|instance| {
                let mut given = instance.substitutions.iter();
                given.any(|(_, with)| finds_priming_form(&instance.params, with, defs, visited))
            })
    };
    visit_subexpressions(body, &|expr| {
        is_priming_form(expr)
            || match expr {
                Expr::Let(name, binding, _) => {
                    let mut local = local.borrow_mut();
                    local.insert(name.clone());
                    local.extend(
                        parameterized_let_op(binding)
                            .into_iter()
                            .flat_map(|op| op.0),
                    );
                    false
                }
                Expr::Lambda(params, _) => {
                    local.borrow_mut().extend(params.iter().cloned());
                    false
                }
                Expr::Var(name) => named_definition(defs, name)
                    .is_some_and(|found| in_definition(found.into_owned())),
                Expr::FnCall(name, _) | Expr::CustomOp(name, _, _) => {
                    match named_definition(defs, name) {
                        Some(found) => in_definition(found.into_owned()),
                        None => !local.borrow().contains(name),
                    }
                }
                Expr::QualifiedCall(instance, op, _) => {
                    let instances = instances_meant_anywhere(instance);
                    let operators: Vec<Definition> = instances
                        .iter()
                        .filter_map(|instance| Some(instance_operator(instance, op)?.1))
                        .collect();
                    operators.is_empty()
                        || operators.into_iter().any(in_definition)
                        || instances.iter().any(in_substitutions)
                }
                _ => false,
            }
    })
}

/// [`definition`], or that of a parameterized instance as written in its module, whose
/// other definitions name it by the [`instance_key`](crate::ast::instance_key).
fn named_definition<'a>(defs: &'a Definitions, name: &Arc<str>) -> Option<Cow<'a, Definition>> {
    definition(defs, name).or_else(|| Some(Cow::Owned(written_definition(name)?.1)))
}

/// The definition that a parameterized instance keeps by the key `name`, and that instance.
fn written_definition(name: &Arc<str>) -> Option<(Arc<str>, Definition)> {
    name.match_indices('.').find_map(|(dot, _)| {
        let alias = &name[..dot];
        let instance = super::global_state::parameterized_instance(alias)?;
        Some((alias.into(), instance.module_defs.get(name)?.clone()))
    })
}

/// The address of an expression, which names it while it is held.
fn place(expr: &Expr) -> usize {
    std::ptr::from_ref(expr) as usize
}

/// The [place] of `expr` and of each expression in it, in the same order for a copy of it.
fn places(expr: &Expr) -> Vec<usize> {
    let found = RefCell::new(Vec::new());
    visit_subexpressions(expr, &|part| {
        found.borrow_mut().push(place(part));
        false
    });
    found.into_inner()
}

/// An operator passed as an argument or named by a `LET`.
#[derive(Clone)]
enum PassedOperator {
    /// Its parameters and body, and the owner of what it is written in.
    Written(Vec<Arc<str>>, Arc<Expr>, usize),
    /// What the name stands for in the definition of this owner.
    Named(LocalName),
}

/// A name and the owner ([`PrimeSearch::owner_of`]) of the definition that it is local to.
type LocalName = (usize, Arc<str>);

/// In a [`LocalName`], any definition: no expression has this address.
const ANYWHERE: usize = 0;

/// The owner of what stands in a module outside its definitions, where the module is not an
/// instance with parameters: no expression has this address either.
const OUTSIDE_DEFINITIONS: usize = 1;

/// A definition, and the instance with parameters it is written in, which tells what the
/// instances it names are.
type OwnedDefinition = (Definition, Option<Arc<str>>);

/// Definitions of an instance, by the instance and the operator they are reached from.
type ReachedDefinitions = HashMap<(Arc<str>, Arc<str>), Arc<Vec<OwnedDefinition>>>;

/// A call of an operator that is local to a definition: what the arguments pass, and
/// which of them mention the parameter looked at.
struct LocalCall {
    operator: LocalName,
    passed: Vec<Vec<PassedOperator>>,
    mentioning: Vec<bool>,
}

/// One question whether a body primes a parameter, itself or through the names it passes
/// the parameter to. An operator that a local name stands for is looked for among all
/// those the calls met so far give that name, not among those of one call, so each body
/// is looked at once per name.
struct PrimeSearch<'a> {
    defs: &'a Definitions,
    through_instances: bool,
    /// The names looked at, each with the [place] of the body searched for it and its owner.
    followed: RefCell<BTreeSet<(usize, LocalName)>>,
    /// The owners of the definitions of instances with parameters, by [place] and instance.
    owners: RefCell<HashMap<(usize, Arc<str>), usize>>,
    /// The instance with parameters that an owner is a definition of.
    modules: RefCell<HashMap<usize, Arc<str>>>,
    /// Instances whose `WITH` expressions have a [place] in use.
    held_instances: RefCell<Vec<Arc<super::ParameterizedInstance>>>,
    /// The instances whose substitutions have been given, each with the owner of its `WITH`.
    given: RefCell<BTreeSet<(Arc<str>, usize)>>,
    /// What [`PrimeSearch::reached_from`] found, by instance and operator.
    reached: RefCell<ReachedDefinitions>,
    /// Bodies whose [place] is in use.
    held: RefCell<Vec<Arc<Expr>>>,
    /// The bodies of `LAMBDA`s and `LET` operators, by the [place] they are written at.
    written: RefCell<HashMap<usize, Arc<Expr>>>,
    /// The [place] each part of those bodies has where it is written, by its own.
    origins: RefCell<HashMap<usize, usize>>,
    operators: RefCell<HashMap<LocalName, Vec<PassedOperator>>>,
    calls: RefCell<Vec<Arc<LocalCall>>>,
}

impl<'a> PrimeSearch<'a> {
    fn new(defs: &'a Definitions, through_instances: bool) -> Self {
        Self {
            defs,
            through_instances,
            followed: RefCell::default(),
            owners: RefCell::default(),
            modules: RefCell::default(),
            held_instances: RefCell::default(),
            given: RefCell::default(),
            reached: RefCell::default(),
            held: RefCell::default(),
            written: RefCell::default(),
            origins: RefCell::default(),
            operators: RefCell::default(),
            calls: RefCell::default(),
        }
    }

    fn finds(&self, body: &Expr, params: &[Arc<str>]) -> bool {
        names_priming_form(body, self.defs)
            && (self.primes_any(body, params, place(body)) || self.local_calls_prime())
    }

    /// What stands for the definition with `body`, written in the instance `module`: its
    /// [place], or another number for each such instance, as two can share a body.
    fn owner_of(&self, body: &Arc<Expr>, module: Option<&Arc<str>>) -> usize {
        self.held.borrow_mut().push(body.clone());
        match module {
            Some(module) => self.owner_in(place(body), module),
            None => place(body),
        }
    }

    fn owner_in(&self, place: usize, module: &Arc<str>) -> usize {
        let mut owners = self.owners.borrow_mut();
        let next = usize::MAX - owners.len();
        let owner = *owners.entry((place, module.clone())).or_insert(next);
        self.modules.borrow_mut().insert(owner, module.clone());
        owner
    }

    /// The owner of the `WITH` of the instance `alias`, which the definition of `owner` uses:
    /// that definition if a `LET` in it declares the instance.
    fn owner_of_substitutions(&self, alias: &str, owner: usize) -> usize {
        if crate::ast::is_let_instance_alias(alias) {
            return owner;
        }
        let module = self.modules.borrow().get(&owner).cloned();
        module.map_or(OUTSIDE_DEFINITIONS, |module| {
            self.owner_in(OUTSIDE_DEFINITIONS, &module)
        })
    }

    /// The instances that `instance`, written in the definition of `owner`, can be.
    fn instances_in(&self, instance: &Expr, owner: usize) -> Vec<Expr> {
        instances_meant(instance, self.modules.borrow().get(&owner))
    }

    /// The definition `name` names, unless it is local.
    fn known_definition(&self, name: &Arc<str>) -> Option<OwnedDefinition> {
        match definition(self.defs, name) {
            Some(found) => Some((found.into_owned(), None)),
            None => written_definition(name).map(|(module, found)| (found, Some(module))),
        }
    }

    /// Whether a call of a local operator primes the parameter, for every operator its
    /// name can stand for, until no call gives a name another operator.
    fn local_calls_prime(&self) -> bool {
        let mut answered = BTreeSet::new();
        loop {
            let calls = self.calls.borrow().clone();
            let before = answered.len();
            for (index, call) in calls.iter().enumerate() {
                for (params, body, owner) in self.stands_for(&call.operator) {
                    if params.len() == call.mentioning.len()
                        && answered.insert((index, place(&body), owner))
                        && self.call_primes(&params, &body, owner, &call.passed, &call.mentioning)
                    {
                        return true;
                    }
                }
            }
            if answered.len() == before {
                return false;
            }
        }
    }

    /// The operators `name` can stand for, through the local names passed for it. A name
    /// given nothing in its definition can be a constant of an instanced module, which
    /// stands for what has that name where the instance is: any operator given that name.
    fn stands_for(&self, name: &LocalName) -> Vec<(Vec<Arc<str>>, Arc<Expr>, usize)> {
        let operators = self.operators.borrow();
        let mut seen = BTreeSet::from([name.clone()]);
        let mut names = vec![name.clone()];
        let mut found = Vec::new();
        while let Some(name) = names.pop() {
            let given = operators
                .get(&name)
                .or_else(|| operators.get(&(ANYWHERE, name.1)));
            for operator in given.into_iter().flatten() {
                match operator {
                    PassedOperator::Written(params, body, owner) => {
                        found.push((params.clone(), body.clone(), *owner));
                    }
                    PassedOperator::Named(other) => {
                        if seen.insert(other.clone()) {
                            names.push(other.clone());
                        }
                    }
                }
            }
        }
        found
    }

    fn is_local_operator(&self, name: &LocalName) -> bool {
        self.operators.borrow().contains_key(name)
    }

    fn give(&self, (owner, name): LocalName, operators: &[PassedOperator]) {
        if operators.is_empty() {
            return;
        }
        self.add_operators((ANYWHERE, name.clone()), operators);
        self.add_operators((owner, name), operators);
    }

    fn add_operators(&self, name: LocalName, operators: &[PassedOperator]) {
        let mut known = self.operators.borrow_mut();
        let known = known.entry(name).or_default();
        for operator in operators {
            let is_known = known.iter().any(|other| match (operator, other) {
                (PassedOperator::Written(_, a, of), PassedOperator::Written(_, b, by)) => {
                    Arc::ptr_eq(a, b) && of == by
                }
                (PassedOperator::Named(a), PassedOperator::Named(b)) => a == b,
                _ => false,
            });
            if !is_known {
                known.push(operator.clone());
            }
        }
    }

    fn written_body(&self, body: &Expr) -> Arc<Expr> {
        let origin = self.origin(body);
        if let Some(held) = self.written.borrow().get(&origin) {
            return held.clone();
        }
        let held = Arc::new(body.clone());
        let origins: Vec<(usize, usize)> = places(&held)
            .into_iter()
            .zip(places(body))
            .map(|(copy, written)| (copy, self.origin_of(written)))
            .collect();
        self.origins.borrow_mut().extend(origins);
        self.written.borrow_mut().insert(origin, held.clone());
        held
    }

    /// The [place] at which `expr`, which can be in a body held here, is written.
    fn origin(&self, expr: &Expr) -> usize {
        self.origin_of(place(expr))
    }

    fn origin_of(&self, place: usize) -> usize {
        self.origins.borrow().get(&place).copied().unwrap_or(place)
    }

    /// The operators `arg` can be, in the definition at `owner`.
    fn passed_operators(&self, arg: &Expr, owner: usize) -> Vec<PassedOperator> {
        let defined = |((params, body), module): OwnedDefinition| {
            (!params.is_empty()).then(|| {
                let owner = self.owner_of(&body, module.as_ref());
                PassedOperator::Written(params, body, owner)
            })
        };
        match arg {
            Expr::Lambda(params, body) => vec![PassedOperator::Written(
                params.clone(),
                self.written_body(body),
                owner,
            )],
            Expr::Var(name) => {
                let local = (owner, name.clone());
                let known = self.is_local_operator(&local);
                let definition = (!known)
                    .then(|| self.known_definition(name))
                    .flatten()
                    .and_then(defined);
                std::iter::once(PassedOperator::Named(local))
                    .chain(definition)
                    .collect()
            }
            Expr::QualifiedCall(instance, op, args) if args.is_empty() => self
                .instances_in(instance, owner)
                .iter()
                .filter_map(|instance| owned_operator(instance, op))
                .filter_map(defined)
                .collect(),
            _ => Vec::new(),
        }
    }

    /// Whether the operator `op` of `instance`, if a `LET` declares that, primes one of the
    /// `names` around the `LET`: in an operator its `WITH` gives the instance, or because it
    /// primes a name of its module that stands for an expression of one of them.
    fn let_instance_primes(
        &self,
        instance: &Expr,
        op: &Arc<str>,
        names: &[Arc<str>],
        owner: usize,
    ) -> bool {
        let Some(alias) =
            instance_alias(instance).filter(|alias| crate::ast::is_let_instance_alias(alias))
        else {
            return false;
        };
        let mut primed_there: Vec<Arc<str>> = names.to_vec();
        if let Some(instance) = super::global_state::parameterized_instance(alias) {
            self.held_instances.borrow_mut().push(instance.clone());
            let given = &instance.substitutions;
            primed_there.retain(|name| {
                !instance.params.contains(name) && !given.iter().any(|(target, _)| target == name)
            });
            for (target, with) in given {
                if names.iter().any(|name| self.follow(with, name, owner)) {
                    return true;
                }
                let module = self.modules.borrow().get(&owner).cloned();
                let reads = |name: &Arc<str>| {
                    mentions(with, name)
                        || used_instance_reads(with, name, &RefCell::default(), module.as_ref())
                };
                if names.iter().any(reads) {
                    primed_there.push(target.clone());
                }
            }
        }
        self.reached_from(alias, op)
            .iter()
            .any(|((params, body), module)| {
                let owner = self.owner_of(body, module.as_ref());
                primed_there
                    .iter()
                    .filter(|name| !params.contains(name))
                    .any(|name| self.follow(body, name, owner))
            })
    }

    /// The definition `op` of the instance `alias`, and those of that instance it names,
    /// directly or through others.
    fn reached_from(&self, alias: &Arc<str>, op: &Arc<str>) -> Arc<Vec<OwnedDefinition>> {
        let key = (alias.clone(), op.clone());
        if let Some(known) = self.reached.borrow().get(&key) {
            return known.clone();
        }
        let mut seen = BTreeSet::from([crate::ast::instance_key(alias, op)]);
        let mut names: Vec<Arc<str>> = seen.iter().cloned().collect();
        let mut found = Vec::new();
        while let Some(name) = names.pop() {
            let Some(definition) = definition_of_instance(alias, &name) else {
                continue;
            };
            for named in names_called(&definition.0.1) {
                if seen.insert(named.clone()) {
                    names.push(named);
                }
            }
            found.push(definition);
        }
        let found = Arc::new(found);
        self.reached.borrow_mut().insert(key, found.clone());
        found
    }

    /// Lets the constant operators of an instance with parameters stand for what its `WITH`
    /// gives them, in the definition of `owner` that uses it.
    fn give_substitutions(&self, instance: &Expr, owner: usize) {
        let Some(alias) = instance_alias(instance) else {
            return;
        };
        let owner = self.owner_of_substitutions(alias, owner);
        if !self.given.borrow_mut().insert((alias.clone(), owner)) {
            return;
        }
        let Some(instance) = super::global_state::parameterized_instance(alias) else {
            return;
        };
        self.held_instances.borrow_mut().push(instance.clone());
        for (target, with) in &instance.substitutions {
            self.give(
                (ANYWHERE, target.clone()),
                &self.passed_operators(with, owner),
            );
        }
    }

    /// Whether `body` primes `name`, unless the question has looked at it before.
    fn follow(&self, body: &Expr, name: &Arc<str>, owner: usize) -> bool {
        self.followed
            .borrow_mut()
            .insert((self.origin(body), (owner, name.clone())))
            && self.primes_any(body, std::slice::from_ref(name), owner)
    }

    fn call_primes(
        &self,
        params: &[Arc<str>],
        body: &Arc<Expr>,
        owner: usize,
        passed: &[Vec<PassedOperator>],
        mentioning: &[bool],
    ) -> bool {
        for (param, operators) in params.iter().zip(passed) {
            self.give((owner, param.clone()), operators);
        }
        self.held.borrow_mut().push(body.clone());
        params
            .iter()
            .zip(mentioning)
            .any(|(param, mentions)| *mentions && self.follow(body, param, owner))
    }

    fn all_passed(&self, args: &[&Expr], owner: usize) -> Vec<Vec<PassedOperator>> {
        if !self.through_instances {
            return Vec::new();
        }
        args.iter()
            .map(|arg| self.passed_operators(arg, owner))
            .collect()
    }

    /// Whether a call of the operator `callee`, defined as `definition`, primes what
    /// `mentions` finds in `args`. A call of an operator that is, or may turn out to be,
    /// local to the definition at `owner` is kept for [`Self::local_calls_prime`].
    fn called_primes(
        &self,
        callee: Option<&Arc<str>>,
        definition: impl FnOnce() -> Option<OwnedDefinition>,
        args: &[&Expr],
        owner: usize,
        mentions: &dyn Fn(&Expr) -> bool,
    ) -> bool {
        let local = callee
            .filter(|_| self.through_instances)
            .map(|callee| (owner, callee.clone()));
        let is_local = local
            .as_ref()
            .is_some_and(|name| self.is_local_operator(name));
        let definition = (!is_local).then(definition).flatten();
        let mentioning: Vec<bool> = args.iter().map(|arg| mentions(arg)).collect();
        let is_mentioned = mentioning.contains(&true);
        if definition.is_some() && !is_mentioned {
            return false;
        }
        let passed = self.all_passed(args, owner);
        let primes = definition.is_some_and(|((params, body), module)| {
            let owner = self.owner_of(&body, module.as_ref());
            params.len() == args.len()
                && self.call_primes(&params, &body, owner, &passed, &mentioning)
        });
        if !primes && let Some(operator) = local {
            self.calls.borrow_mut().push(Arc::new(LocalCall {
                operator,
                passed,
                mentioning,
            }));
        }
        primes
    }

    /// Whether `body`, a part of the definition at `owner`, primes one of `params`.
    fn primes_any(&self, body: &Expr, params: &[Arc<str>], owner: usize) -> bool {
        let is_param = |name: &Arc<str>| params.contains(name);
        let mentions = |e: &Expr| {
            visit_subexpressions(
                e,
                &|leaf| matches!(leaf, Expr::Var(n) | Expr::Prime(n) | Expr::FnCall(n, _) if is_param(n)),
            )
        };
        let primes = |e: &Expr| match e {
            Expr::Prime(name) => is_param(name),
            Expr::Unchanged(names) => names.iter().any(is_param),
            Expr::Let(name, binding, _) if name.as_ref() == "$primed" => params
                .iter()
                .any(|param| is_read_in_next_state(binding, param, self.through_instances)),
            Expr::DiamondAction(_, subscript) | Expr::BoxAction(_, subscript) => {
                mentions(subscript)
            }
            Expr::FnCall(callee, args) => {
                let args: Vec<&Expr> = args.iter().collect();
                let definition = || self.known_definition(callee);
                self.called_primes(Some(callee), definition, &args, owner, &mentions)
            }
            Expr::CustomOp(callee, l, r) => {
                let definition = || self.known_definition(callee);
                self.called_primes(Some(callee), definition, &[l, r], owner, &mentions)
            }
            Expr::Let(name, binding, let_body) if self.through_instances => {
                let operators = match parameterized_let_op(binding) {
                    Some((params, body)) => {
                        vec![PassedOperator::Written(
                            params,
                            self.written_body(body),
                            owner,
                        )]
                    }
                    None => self.passed_operators(binding, owner),
                };
                self.give((owner, name.clone()), &operators);
                mentions(binding) && self.follow(let_body, name, owner)
            }
            Expr::QualifiedCall(instance, op, args) if self.through_instances => {
                let instance_args = match instance.as_ref() {
                    Expr::FnCall(_, instance_args) => instance_args.as_slice(),
                    _ => &[],
                };
                let args: Vec<&Expr> = args.iter().collect();
                instance_args.iter().any(mentions)
                    || self.instances_in(instance, owner).iter().any(|instance| {
                        self.give_substitutions(instance, owner);
                        let operator = || owned_operator(instance, op);
                        self.let_instance_primes(instance, op, params, owner)
                            || self.called_primes(None, operator, &args, owner, &mentions)
                    })
            }
            _ => false,
        };
        visit_subexpressions(body, &primes)
    }
}

/// Whether `operand`, which is evaluated in the next state, reads the `name` around it, also
/// through an instance a `LET` declares when those of the run are known: not where a `LET`
/// that `operand` starts with defines the name again.
fn is_read_in_next_state(operand: &Expr, name: &Arc<str>, through_instances: bool) -> bool {
    let is_name = |part: &Expr| matches!(part, Expr::Var(n) | Expr::Prime(n) | Expr::FnCall(n, _) if n == name);
    let reads = |expr: &Expr| {
        visit_subexpressions(expr, &is_name)
            || through_instances
                && crate::substitution::has_let_instance()
                && let_instance_reads(expr, name)
    };
    let mut inside = operand;
    while let Expr::Let(defined, binding, body) = inside {
        if defined.as_ref() != "_params" && reads(binding) {
            return true;
        }
        if defined == name {
            return false;
        }
        inside = body;
    }
    reads(inside)
}

/// `binding`, a value a `LET` around `body` binds to `name`, as an operator when an instance a
/// `LET` declares primes the name in one of its definitions: its value there is that of the
/// next state.
pub(crate) fn operator_primed_by_instance(
    name: &Arc<str>,
    binding: &Expr,
    body: &Expr,
    defs: &Definitions,
) -> Option<Expr> {
    if !crate::substitution::has_let_instance()
        || matches!(binding, Expr::FnDef(..) | Expr::Lambda(..))
    {
        return None;
    }
    let search = PrimeSearch::new(defs, true);
    let is_primed = visit_subexpressions(body, &|part| match part {
        Expr::QualifiedCall(instance, op, _) => {
            search.let_instance_primes(instance, op, std::slice::from_ref(name), place(body))
        }
        _ => false,
    });
    is_primed.then(|| crate::substitution::evaluated_where_used(binding.clone()))
}

/// The operator `op` of the instance `I` or `P(args)`, under the key the
/// instance's definitions know it by, as written in the instanced module.
pub(super) fn instance_operator(instance: &Expr, op: &Arc<str>) -> Option<(Arc<str>, Definition)> {
    use super::global_state::{PARAMETERIZED_INSTANCES, RESOLVED_INSTANCES};
    match instance {
        Expr::Var(name) => RESOLVED_INSTANCES.with(|instances| {
            let definition = instances.borrow().get(name)?.get(op)?.clone();
            Some((crate::ast::instance_key(name, op), definition))
        }),
        Expr::FnCall(name, _) => PARAMETERIZED_INSTANCES.with(|instances| {
            let key = crate::ast::instance_key(name, op);
            let definition = instances.borrow().get(name)?.module_defs.get(&key)?.clone();
            Some((key, definition))
        }),
        _ => None,
    }
}

/// [`instance_operator`], with the instance whose text it is when that has parameters.
fn owned_operator(instance: &Expr, op: &Arc<str>) -> Option<OwnedDefinition> {
    let module = match instance {
        Expr::FnCall(alias, _) => Some(alias.clone()),
        _ => None,
    };
    Some((instance_operator(instance, op)?.1, module))
}

fn instance_alias(instance: &Expr) -> Option<&Arc<str>> {
    match instance {
        Expr::Var(alias) | Expr::FnCall(alias, _) => Some(alias),
        _ => None,
    }
}

/// The instances of the run that `instance`, `I` or `P(args)`, can be where it is written. The
/// text of `module`, an instance with parameters, names those of its module as they are
/// written there, and all other text has the names of the run. Where the module is not known,
/// a name that the run does not have can be one of any module.
fn instances_meant(instance: &Expr, module: Option<&Arc<str>>) -> Vec<Expr> {
    let Some(alias) = instance_alias(instance) else {
        return Vec::new();
    };
    let of_module = module.and_then(|module| super::global_state::instance_in(module, alias));
    match of_module {
        Some(meant) => vec![meant],
        None if super::global_state::is_instance_of_run(alias) => vec![instance.clone()],
        None => super::global_state::instances_named(alias),
    }
}

/// [`instances_meant`] by text of any module.
fn instances_meant_anywhere(instance: &Expr) -> Vec<Expr> {
    let Some(alias) = instance_alias(instance) else {
        return Vec::new();
    };
    let of_run = super::global_state::is_instance_of_run(alias).then(|| instance.clone());
    let named = super::global_state::instances_named(alias);
    of_run.into_iter().chain(named).collect()
}

/// The definition that a definition of the instance `alias` of the run calls by `name`, if it
/// is one of an instance.
fn definition_of_instance(alias: &Arc<str>, name: &Arc<str>) -> Option<OwnedDefinition> {
    let resolved = |alias: &str, op: &str| {
        super::global_state::RESOLVED_INSTANCES
            .with(|instances| instances.borrow().get(alias)?.get(op).cloned())
    };
    let by_key = || {
        name.match_indices('.')
            .find_map(|(dot, _)| resolved(&name[..dot], &name[dot + 1..]))
    };
    match written_definition(name) {
        Some((module, definition)) => Some((definition, Some(module))),
        None => Some((resolved(alias, name).or_else(by_key)?, None)),
    }
}

/// The names of definitions that `expr` calls or passes on.
fn names_called(expr: &Expr) -> BTreeSet<Arc<str>> {
    let names = RefCell::new(BTreeSet::new());
    visit_subexpressions(expr, &|part| {
        if let Expr::Var(name) | Expr::FnCall(name, _) | Expr::CustomOp(name, _, _) = part {
            names.borrow_mut().insert(name.clone());
        }
        false
    });
    names.into_inner()
}

/// The definitions of the instance `alias` of the run, and the substitutions still to be made
/// in them.
fn definitions_of_instance(alias: &Arc<str>) -> (Vec<Definition>, Vec<(Arc<str>, Expr)>) {
    use super::global_state::{PARAMETERIZED_INSTANCES, RESOLVED_INSTANCES};
    let all = |definitions: &Definitions| definitions.values().cloned().collect();
    let resolved = RESOLVED_INSTANCES.with(|instances| instances.borrow().get(alias).map(all));
    if let Some(definitions) = resolved {
        return (definitions, Vec::new());
    }
    PARAMETERIZED_INSTANCES.with(|instances| {
        let instances = instances.borrow();
        let instance = instances.get(alias);
        instance.map_or_else(Default::default, |instance| {
            (all(&instance.module_defs), instance.substitutions.clone())
        })
    })
}

/// Whether an instance a `LET` declares that `expr` uses reads `name` ([`instance_reads`]).
pub(crate) fn let_instance_reads(expr: &Expr, name: &Arc<str>) -> bool {
    used_instance_reads(expr, name, &RefCell::default(), None)
}

/// Whether the instance `alias` of the run, one a `LET` declares, reads `name` where it is
/// used, through its `WITH` expressions, which its definitions hold, or through another such
/// instance that they use.
pub(crate) fn instance_reads(alias: &Arc<str>, name: &Arc<str>) -> bool {
    instance_reads_unless_seen(alias, name, &RefCell::default())
}

/// [`let_instance_reads`] of text of `module`, apart from the instances in `seen`, which can
/// use one another.
fn used_instance_reads(
    expr: &Expr,
    name: &Arc<str>,
    seen: &RefCell<BTreeSet<Arc<str>>>,
    module: Option<&Arc<str>>,
) -> bool {
    visit_subexpressions(expr, &|part| match part {
        Expr::QualifiedCall(instance, ..) => instances_meant(instance, module)
            .iter()
            .filter_map(instance_alias)
            .filter(|alias| crate::ast::is_let_instance_alias(alias))
            .any(|alias| instance_reads_unless_seen(alias, name, seen)),
        _ => false,
    })
}

/// Whether `name` stands primed or under `UNCHANGED` in `expr`, which [`mentions`] does not
/// count.
fn primes_name(expr: &Expr, name: &Arc<str>) -> bool {
    visit_subexpressions(expr, &|part| match part {
        Expr::Prime(primed) => primed == name,
        Expr::Unchanged(names) => names.contains(name),
        _ => false,
    })
}

/// [`instance_reads`], `false` for an instance in `seen`, to which it adds `alias`.
fn instance_reads_unless_seen(
    alias: &Arc<str>,
    name: &Arc<str>,
    seen: &RefCell<BTreeSet<Arc<str>>>,
) -> bool {
    let is_parameter = super::global_state::PARAMETERIZED_INSTANCES.with(|instances| {
        let instances = instances.borrow();
        instances
            .get(alias)
            .is_some_and(|instance| instance.params.contains(name))
    });
    if is_parameter || !seen.borrow_mut().insert(alias.clone()) {
        return false;
    }
    let module = super::global_state::parameterized_instance(alias).map(|_| alias);
    let reads = |text: &Expr| {
        mentions(text, name)
            || primes_name(text, name)
            || used_instance_reads(text, name, seen, module)
    };
    let (definitions, substitutions) = definitions_of_instance(alias);
    definitions
        .iter()
        .any(|(params, body)| !params.contains(name) && reads(body))
        || substitutions.iter().any(|(_, with)| reads(with))
}

/// Whether `expr` can take different values in different states: it refers to a
/// state variable (or primes one), `ENABLED`, or a built-in whose value depends on
/// the run (`TLCGet`, `RandomElement`, time, `TLCExt`'s `Trace` and
/// `TLCGetOrDefault`), directly or through the definitions it calls. A call to an
/// unknown operator counts as a reference.
pub(crate) fn references_state(expr: &Expr, vars: &[Arc<str>], defs: &Definitions) -> bool {
    refers_to_state(expr, defs, &|e| reads_state_itself(e, vars, true))
}

/// [`references_state`] for a constant that the cfg replaces too, whose definition says so.
pub(super) fn varies_in_run(expr: &Expr, vars: &[Arc<str>], defs: &Definitions) -> bool {
    refers_to_state(expr, defs, &|e| {
        !matches!(e, Expr::ReplacedConstant(..)) && reads_state_itself(e, vars, true)
    })
}

/// Whether `expr` reads one of `vars` (or primes a variable, or uses `ENABLED`),
/// directly or through the definitions it calls, the way [`references_state`]
/// walks it, but without counting the built-ins whose value depends on the run:
/// those read no variable, and `Trace` evaluated before every variable is
/// assigned fails as in TLC.
pub(crate) fn reads_variables(expr: &Expr, vars: &[Arc<str>], defs: &Definitions) -> bool {
    refers_to_state(expr, defs, &|e| reads_state_itself(e, vars, false))
}

/// Whether a name for which `is_sought` holds occurs in `expr` or in a definition it uses, also
/// in one that `UNCHANGED` names. A call to an unknown operator counts as an occurrence.
pub(crate) fn has_name(
    expr: &Expr,
    is_sought: &dyn Fn(&Arc<str>) -> bool,
    defs: &Definitions,
) -> bool {
    let unchanged: RefCell<BTreeSet<Arc<str>>> = RefCell::default();
    let occurs = |expr: &Expr| {
        refers_to_state(expr, defs, &|part| match part {
            Expr::Var(name) | Expr::Prime(name) | Expr::FnCall(name, _) => is_sought(name),
            Expr::Unchanged(names) => {
                unchanged.borrow_mut().extend(names.iter().cloned());
                names.iter().any(is_sought)
            }
            _ => false,
        })
    };
    let mut seen: BTreeSet<Arc<str>> = BTreeSet::new();
    let mut found = occurs(expr);
    loop {
        let next = unchanged.borrow_mut().pop_first();
        match next {
            Some(name) if !found && seen.insert(name.clone()) => {
                found = defs.get(&name).is_some_and(|(_, body)| occurs(body));
            }
            Some(_) => {}
            None => return found,
        }
    }
}

/// [`reads_variables`], where a call to an unknown operator, such as one of an instance
/// with parameters, is not counted.
pub(crate) fn is_seen_to_read_variables(
    expr: &Expr,
    vars: &[Arc<str>],
    defs: &Definitions,
) -> bool {
    refers_through_defs(
        expr,
        defs,
        &mut Visits::default(),
        &|e| reads_state_itself(e, vars, false),
        KNOWN_CALLS,
    )
}

/// The parts of an expression and of the definitions it uses, as far as they are known.
const KNOWN_CALLS: Walk = Walk {
    substitutes_operators: true,
    lets: LetScope::Resolved,
    unknown_calls_match: false,
    operator_parameters_match: false,
    skips_enabled: false,
    skips_deferred: false,
    follows_definitions: true,
    asks_primes: false,
};

/// Whether `expr`, a definition it uses or a parameterized instance of the run has an
/// `ENABLED`, which has next states of its own, or a built-in whose evaluation
/// [`evaluation_is_observable`].
pub(super) fn needs_written_arguments(expr: &Expr, defs: &Definitions) -> bool {
    let is_sensitive = |part: &Expr| {
        matches!(
            part,
            Expr::EnabledOp(_)
                | Expr::InstanceEnabled(..)
                | Expr::TLCSet(..)
                | Expr::Print(..)
                | Expr::PrintT(_)
                | Expr::Assert(..)
                | Expr::TLCGet(_)
                | Expr::ReplacedConstant(..)
                | Expr::TLCExt(..)
                | Expr::RandomElement(_)
                | Expr::JavaTime
                | Expr::SystemTime
        )
    };
    super::operator_calls::parameterized_instances_have(&is_sensitive)
        || refers_through_definitions(expr, defs, &is_sensitive)
}

/// [`references_state`], with `call` deciding for a call of an instance's operator, and
/// a call to an unknown operator not counted.
pub(crate) fn references_state_through(
    expr: &Expr,
    vars: &[Arc<str>],
    defs: &Definitions,
    call: &dyn Fn(&Expr) -> bool,
) -> bool {
    refers_through_defs(
        expr,
        defs,
        &mut Visits::default(),
        &|e| reads_state_itself(e, vars, true) || call(e),
        KNOWN_CALLS,
    )
}

/// Whether TLC gives `expr` a level above that of a constant: it reads one of `vars`, primes,
/// is temporal, or uses `TLCGet`. The other built-ins whose value depends on the run are
/// constants to TLC.
pub(crate) fn is_above_constant_level(expr: &Expr, vars: &[Arc<str>], defs: &Definitions) -> bool {
    let is_above = |e: &Expr| {
        matches!(
            e,
            Expr::TLCGet(_)
                | Expr::Always(_)
                | Expr::Eventually(_)
                | Expr::LeadsTo(..)
                | Expr::BoxAction(..)
                | Expr::DiamondAction(..)
                | Expr::WeakFairness(..)
                | Expr::StrongFairness(..)
        ) || matches!(e, Expr::QualifiedCall(_, name, _) if name.as_ref() == "TLCGet")
            || reads_state_itself(e, vars, false)
    };
    refers_through_defs(expr, defs, &mut Visits::default(), &is_above, KNOWN_CALLS)
}

/// The names `expr` binds, in quantifiers and the like, `LET`s, `LAMBDA`s and the
/// parameters of `LET` operators, without the ones the parser makes up.
pub(crate) fn binder_names(expr: &Expr) -> BTreeSet<Arc<str>> {
    let mut names = collected_names(expr, &|e, names| match e {
        Expr::Forall(name, ..)
        | Expr::Exists(name, ..)
        | Expr::Choose(name, ..)
        | Expr::ChooseUnbounded(name, _)
        | Expr::FnDef(name, ..)
        | Expr::SetFilter(name, ..)
        | Expr::SetMap(name, ..) => {
            names.insert(name.clone());
        }
        Expr::Lambda(params, _) => names.extend(params.iter().cloned()),
        Expr::Let(name, binding, _) => {
            if let Some((params, _)) = parameterized_let_op(binding) {
                names.extend(params);
            }
            if name.as_ref() != "_params" {
                names.insert(name.clone());
            }
        }
        _ => {}
    });
    names.retain(|name| {
        !name.starts_with('$') && !name.ends_with('$') && !crate::ast::is_let_instance_alias(name)
    });
    names
}

/// The names `expr` uses as a value or as the operator of a call, those it binds itself
/// included.
pub(crate) fn names_in(expr: &Expr) -> BTreeSet<Arc<str>> {
    collected_names(expr, &|e, names| match e {
        Expr::Var(name) | Expr::Prime(name) | Expr::FnCall(name, _) | Expr::CustomOp(name, ..) => {
            names.insert(name.clone());
        }
        Expr::Unchanged(vars) => names.extend(vars.iter().cloned()),
        _ => {}
    })
}

/// The highest [`crate::substitution::level_inside`] of a name in `expr`.
pub(crate) fn highest_level_inside(expr: &Expr) -> usize {
    let highest = std::cell::Cell::new(0);
    visit_subexpressions(expr, &|part| {
        visit_names(part, &|name| {
            highest.set(highest.get().max(crate::substitution::level_inside(name)));
        });
        false
    });
    highest.get()
}

/// Calls `visit` with the names that `expr` itself uses or binds, those in its parts left
/// out.
pub(crate) fn visit_names(expr: &Expr, visit: &dyn Fn(&Arc<str>)) {
    match expr {
        Expr::Var(name)
        | Expr::Prime(name)
        | Expr::FnCall(name, _)
        | Expr::Forall(name, ..)
        | Expr::Exists(name, ..)
        | Expr::Choose(name, ..)
        | Expr::ChooseUnbounded(name, _)
        | Expr::FnDef(name, ..)
        | Expr::SetFilter(name, ..)
        | Expr::SetMap(name, ..)
        | Expr::CustomOp(name, ..) => visit(name),
        Expr::QualifiedCall(instance, ..) if names_let_instance(instance) => {
            if let Expr::Var(alias) | Expr::FnCall(alias, _) = instance.as_ref() {
                crate::substitution::names_given_to_instance(alias)
                    .for_each(|name| visit(&name.into()));
            }
        }
        Expr::Let(name, binding, _) => {
            visit(name);
            if let Some((params, _)) = parameterized_let_op(binding) {
                params.iter().for_each(visit);
            }
        }
        Expr::Unchanged(names) | Expr::Lambda(names, _) => names.iter().for_each(visit),
        _ => {}
    }
}

/// Whether `expr` names an instance a `LET` declares, or calls an operator of
/// one.
pub(crate) fn names_let_instance(expr: &Expr) -> bool {
    match expr {
        Expr::Var(name) | Expr::FnCall(name, _) => crate::ast::is_let_instance_alias(name),
        Expr::QualifiedCall(instance, ..) => names_let_instance(instance),
        _ => false,
    }
}

/// Whether `expr` uses `name`, as a value, primed or not, as an operator or as the
/// instance a path starts from. A use of a bound variable of that name counts too.
pub(crate) fn uses_name(expr: &Expr, name: &Arc<str>) -> bool {
    refers_through_defs(
        expr,
        &Definitions::new(),
        &mut Visits::default(),
        &|e| match e {
            Expr::Var(used)
            | Expr::Prime(used)
            | Expr::FnCall(used, _)
            | Expr::CustomOp(used, ..) => used == name,
            Expr::Unchanged(vars) => vars.contains(name),
            Expr::QualifiedCall(instance, ..) => uses_name(instance, name),
            _ => false,
        },
        WRITTEN_ALONE,
    )
}

/// The parts of an expression as written, without the definitions it uses.
const WRITTEN_ALONE: Walk = Walk {
    substitutes_operators: false,
    lets: LetScope::Opaque,
    unknown_calls_match: false,
    operator_parameters_match: false,
    skips_enabled: false,
    skips_deferred: false,
    follows_definitions: true,
    asks_primes: false,
};

/// The names `collect` adds for each part of `expr`.
fn collected_names(
    expr: &Expr,
    collect: &dyn Fn(&Expr, &mut BTreeSet<Arc<str>>),
) -> BTreeSet<Arc<str>> {
    let names = RefCell::new(BTreeSet::new());
    refers_through_defs(
        expr,
        &Definitions::new(),
        &mut Visits::default(),
        &|e| {
            collect(e, &mut names.borrow_mut());
            false
        },
        WRITTEN_ALONE,
    );
    names.into_inner()
}

fn reads_state_itself(e: &Expr, vars: &[Arc<str>], counts_run_dependent: bool) -> bool {
    match e {
        Expr::Prime(_) | Expr::Unchanged(_) | Expr::EnabledOp(_) | Expr::InstanceEnabled(..) => {
            true
        }
        Expr::TLCGet(_)
        | Expr::ReplacedConstant(..)
        | Expr::RandomElement(_)
        | Expr::JavaTime
        | Expr::SystemTime
        | Expr::TLCExt(TlcExtOperator::Trace | TlcExtOperator::GetOrDefault, _) => {
            counts_run_dependent
        }
        Expr::Var(name) => vars.contains(name),
        _ => false,
    }
}

fn refers_to_state(expr: &Expr, defs: &Definitions, is_state: &dyn Fn(&Expr) -> bool) -> bool {
    let mut visited = Visits::default();
    refers_through_defs(
        expr,
        defs,
        &mut visited,
        is_state,
        Walk {
            substitutes_operators: true,
            lets: LetScope::Resolved,
            unknown_calls_match: true,
            operator_parameters_match: false,
            skips_enabled: false,
            skips_deferred: false,
            follows_definitions: true,
            asks_primes: false,
        },
    )
}

/// Whether evaluating `expr` once more could be observed: it uses a built-in with
/// a side effect (`TLCSet`, `Print`, `PrintT`) or whose value depends on the run
/// (`TLCGet`, `TLCGetOrDefault`, `RandomElement`, the time), directly or through
/// definitions. A call to an unknown operator counts as one.
pub(crate) fn evaluation_is_observable(expr: &Expr, defs: &Definitions) -> bool {
    let mut visited = Visits::default();
    let is_observable = |e: &Expr| {
        matches!(
            e,
            Expr::TLCSet(..)
                | Expr::Print(..)
                | Expr::PrintT(_)
                | Expr::TLCGet(_)
                | Expr::ReplacedConstant(..)
                | Expr::TLCExt(TlcExtOperator::GetOrDefault, _)
                | Expr::RandomElement(_)
                | Expr::JavaTime
                | Expr::SystemTime
        )
    };
    refers_through_defs(
        expr,
        defs,
        &mut visited,
        &is_observable,
        Walk {
            substitutes_operators: true,
            lets: LetScope::Resolved,
            unknown_calls_match: true,
            operator_parameters_match: false,
            skips_enabled: false,
            skips_deferred: false,
            follows_definitions: true,
            asks_primes: false,
        },
    )
}

/// Whether `expr`, or a definition it uses, reads `Trace`, the path the search reached the
/// state by.
pub(crate) fn depends_on_path(expr: &Expr, defs: &Definitions) -> bool {
    refers_through_definitions(expr, defs, &|part| {
        matches!(part, Expr::TLCExt(TlcExtOperator::Trace, _))
    })
}

/// Whether `expr`, a definition it uses or a parameterized instance of the run names an
/// infinite set: `Nat`, `Int`, `STRING`, a constant that has one as its value or in it, or
/// `Seq(S)`. A register can hold one, so reading one counts too. Any other one that appears while `expr` is evaluated comes from the state.
pub(crate) fn names_infinite_set(expr: &Expr, env: &Env, defs: &Definitions) -> bool {
    let is_infinite_set = |part: &Expr| match part {
        Expr::Var(name) => env.get(name).is_some_and(holds_infinite),
        Expr::Lit(value) => holds_infinite(value),
        Expr::SeqSet(_) | Expr::TLCGet(_) | Expr::TLCExt(TlcExtOperator::GetOrDefault, _) => true,
        _ => false,
    };
    super::global_state::any_in_parameterized_instances(&|text| {
        visit_subexpressions(text, &is_infinite_set)
    }) || refers_through_definitions(expr, defs, &is_infinite_set)
}

/// Whether the inference engine leaves `expr` to the walker, having `seen` this while it
/// looked for candidate values: an effect, or a set that cannot be enumerated. The
/// candidates come from every conjunct and disjunct, so only the walker, which takes them
/// in order as TLC does, tells whether the elements of the set are needed.
pub(crate) fn needs_walk_in_order(
    expr: &Expr,
    defs: &Definitions,
    seen: super::global_state::EffectsSeen,
) -> bool {
    seen.effect_run
        || seen.enumeration_refused
        || (seen.register_read
            && refers_through_defs(
                expr,
                defs,
                &mut Visits::default(),
                &|e: &Expr| matches!(e, Expr::TLCSet(..)),
                Walk {
                    substitutes_operators: true,
                    lets: LetScope::Resolved,
                    unknown_calls_match: true,
                    operator_parameters_match: false,
                    skips_enabled: false,
                    skips_deferred: false,
                    follows_definitions: true,
                    asks_primes: false,
                },
            ))
}

/// Whether `expr`, or a definition it uses, holds a node for which `leaf` holds.
pub(crate) fn refers_through_definitions(
    expr: &Expr,
    defs: &Definitions,
    leaf: &dyn Fn(&Expr) -> bool,
) -> bool {
    let mut visited = Visits::default();
    refers_through_defs(
        expr,
        defs,
        &mut visited,
        leaf,
        Walk {
            lets: LetScope::Resolved,
            unknown_calls_match: false,
            operator_parameters_match: false,
            skips_enabled: false,
            substitutes_operators: true,
            skips_deferred: true,
            follows_definitions: true,
            asks_primes: false,
        },
    )
}

/// The names `expr` and the definitions of `defs` it uses refer to, each prime by
/// its primed name too; `None` when evaluating it may read a name its text does not
/// show: an instance's definitions, the state an `ENABLED` or `Trace` reads, and the
/// next state a primed definition is evaluated in.
pub(crate) fn names_read(expr: &Expr, defs: &Definitions) -> Option<BTreeSet<Arc<str>>> {
    let found: RefCell<Vec<Arc<str>>> = RefCell::new(Vec::new());
    let read = |name: &Arc<str>| found.borrow_mut().push(name.clone());
    let read_with_prime = |name: &Arc<str>| {
        read(name);
        found.borrow_mut().push(crate::intern::primed_name(name));
        defs.contains_key(name)
    };
    let hidden = |node: &Expr| match node {
        Expr::Var(name) | Expr::FnCall(name, _) | Expr::CustomOp(name, ..) => {
            read(name);
            false
        }
        Expr::SelectSeq(_, operator) | Expr::SortSeq(_, operator) => {
            if let Expr::Var(name) = operator.as_ref() {
                read(name);
            }
            false
        }
        Expr::OldValue => {
            read(&crate::intern::intern("@"));
            false
        }
        Expr::Prime(name) => read_with_prime(name),
        Expr::Unchanged(names) => names
            .iter()
            .fold(false, |hidden, name| read_with_prime(name) | hidden),
        Expr::QualifiedCall(..)
        | Expr::EnabledOp(_)
        | Expr::InstanceEnabled(..)
        | Expr::TLCExt(..)
        | Expr::Always(_)
        | Expr::Eventually(_)
        | Expr::LeadsTo(..)
        | Expr::WeakFairness(..)
        | Expr::StrongFairness(..)
        | Expr::BoxAction(..)
        | Expr::DiamondAction(..) => true,
        _ => false,
    };
    let as_written = Definitions::new();
    if refers_through_definitions(expr, &as_written, &hidden) {
        return None;
    }
    let mut names = BTreeSet::new();
    loop {
        let next = found.borrow_mut().pop();
        let Some(name) = next else {
            return Some(names);
        };
        let definition = defs.get(&name).map(|(_, body)| body);
        if names.insert(name)
            && let Some(body) = definition
            && refers_through_definitions(body, &as_written, &hidden)
        {
            return None;
        }
    }
}

/// Whether `body` reads `name` inside an `ENABLED`, directly, through a `LET`
/// name bound to an expression of it, or through the parameter of an operator of
/// `defs` or of an instance it is passed to (`Apply(G, x')` with
/// `Apply(F(_), v) == F(v)` and `G(b) == ENABLED ...`, or `I!En(x')`), however
/// the arguments of a recursive call rotate. `ENABLED` binds the primed
/// variables of its action, so an argument or `LET` binding that primes a
/// variable is read there by substitution, not by its value in the step:
/// `Op(x')` with `Op(a) == ENABLED (a = 1 /\ x' = 0)` is never enabled, as in TLC.
pub(crate) fn enabled_reads(body: &Expr, name: &Arc<str>, defs: &Definitions) -> bool {
    let (read, passed) = read_or_passed(body, name, defs);
    read || parameters_read_by_enabled(passed, defs)
}

/// An operator parameter: the operator's body and the parameter's name.
type Parameter = (Arc<Expr>, Arc<str>);

/// Per operator parameter (body address and parameter name): the body, and
/// whether an `ENABLED` reads the parameter ([`enabled_reads`]).
type EnabledParameters = HashMap<(usize, Arc<str>), (Arc<Expr>, bool)>;

thread_local! {
    static ENABLED_PARAMETERS: RefCell<EnabledParameters> = RefCell::new(HashMap::new());
}

const ENABLED_PARAMETERS_CAPACITY: usize = 4096;

/// Whether `body` reads `name` inside an `ENABLED`, directly or through a `LET`,
/// and the operator parameters it passes `name` to.
fn read_or_passed(body: &Expr, name: &Arc<str>, defs: &Definitions) -> (bool, Vec<Parameter>) {
    let passed = RefCell::new(Vec::new());
    let pass = |callee_params: &[Arc<str>], callee_body: &Arc<Expr>, args: &[Expr]| {
        passed.borrow_mut().extend(
            args.iter()
                .zip(callee_params)
                .filter(|(arg, _)| expr_references(arg, name))
                .map(|(_, param)| (callee_body.clone(), param.clone())),
        );
        false
    };
    let read = refers_through_definitions(body, &Definitions::new(), &|node| match node {
        Expr::EnabledOp(action) | Expr::InstanceEnabled(_, action) => expr_references(action, name),
        Expr::Let(bound, binding, let_body) if bound != name && expr_references(binding, name) => {
            let (read, let_passed) = read_or_passed(let_body, bound, defs);
            passed.borrow_mut().extend(let_passed);
            read
        }
        Expr::FnCall(callee, args) => match definition(defs, callee).as_deref() {
            Some((callee_params, callee_body)) if callee_params.len() == args.len() => {
                pass(callee_params, callee_body, args)
            }
            _ => false,
        },
        Expr::CustomOp(callee, l, r) => match definition(defs, callee).as_deref() {
            Some((callee_params, callee_body)) if callee_params.len() == 2 => {
                pass(callee_params, callee_body, &[(**l).clone(), (**r).clone()])
            }
            _ => false,
        },
        Expr::QualifiedCall(instance, op, args) => match instance_operator(instance, op) {
            Some((_, (op_params, op_body))) if op_params.len() == args.len() => {
                pass(&op_params, &op_body, args)
            }
            _ => false,
        },
        _ => false,
    });
    (read, passed.into_inner())
}

/// Whether an `ENABLED` reads one of `parameters`, or a parameter they are
/// passed on to: a search over the operator parameters reached, each walked
/// once, whose verdicts are remembered per parameter. A parameter from which no
/// read is reached is remembered as unread with every parameter it reaches.
fn parameters_read_by_enabled(parameters: Vec<Parameter>, defs: &Definitions) -> bool {
    let mut pending = parameters;
    let mut unread: HashMap<(usize, Arc<str>), Arc<Expr>> = HashMap::new();
    while let Some((body, param)) = pending.pop() {
        let key = (Arc::as_ptr(&body) as usize, param.clone());
        if unread.contains_key(&key) {
            continue;
        }
        let known =
            ENABLED_PARAMETERS.with(|cache| cache.borrow().get(&key).map(|(_, read)| *read));
        match known {
            Some(true) => return true,
            Some(false) => continue,
            None => {}
        }
        let (read, passed) = read_or_passed(&body, &param, defs);
        if read {
            remember_enabled_parameters([(key, (body, true))]);
            return true;
        }
        unread.insert(key, body);
        pending.extend(passed);
    }
    if !unread.is_empty() {
        remember_enabled_parameters(unread.into_iter().map(|(key, body)| (key, (body, false))));
    }
    false
}

fn remember_enabled_parameters(
    verdicts: impl IntoIterator<Item = ((usize, Arc<str>), (Arc<Expr>, bool))>,
) {
    ENABLED_PARAMETERS.with(|cache| {
        let mut cache = cache.borrow_mut();
        if cache.len() >= ENABLED_PARAMETERS_CAPACITY {
            cache.clear();
        }
        cache.extend(verdicts);
    });
}

/// Whether the definition `name` with body `body` calls itself, directly or
/// through the definitions it calls, before any operator argument is substituted.
pub(crate) fn calls_itself(name: &Arc<str>, body: &Expr, defs: &Definitions) -> bool {
    refers_through_named_definitions(
        body,
        defs,
        &|e| matches!(e, Expr::FnCall(callee, _) | Expr::CustomOp(callee, ..) if callee == name),
    )
}

/// Whether `expr` itself contains a temporal operator, directly or through the
/// definitions it calls, counting a call of an unknown operator (an operator
/// parameter) as not temporal.
pub(crate) fn defines_temporal(expr: &Expr, defs: &Definitions) -> bool {
    refers_through_named_definitions(expr, defs, &is_temporal_operator)
}

/// Whether `expr`, read as a state predicate, contains a temporal operator, directly or
/// through the definitions it uses, outside the action of an `ENABLED`.
pub(crate) fn hides_temporal_operator(expr: &Expr, defs: &Definitions) -> bool {
    let mut visited = Visits::default();
    refers_through_defs(
        expr,
        defs,
        &mut visited,
        &is_temporal_operator,
        Walk {
            substitutes_operators: true,
            lets: LetScope::Resolved,
            unknown_calls_match: false,
            operator_parameters_match: false,
            skips_enabled: true,
            skips_deferred: false,
            follows_definitions: true,
            asks_primes: false,
        },
    )
}

fn refers_through_named_definitions(
    expr: &Expr,
    defs: &Definitions,
    leaf: &dyn Fn(&Expr) -> bool,
) -> bool {
    let mut visited = Visits::default();
    refers_through_defs(
        expr,
        defs,
        &mut visited,
        leaf,
        Walk {
            lets: LetScope::Resolved,
            unknown_calls_match: false,
            operator_parameters_match: false,
            skips_enabled: false,
            substitutes_operators: false,
            skips_deferred: true,
            follows_definitions: true,
            asks_primes: false,
        },
    )
}

fn is_temporal_operator(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Always(_)
            | Expr::Eventually(_)
            | Expr::LeadsTo(_, _)
            | Expr::WeakFairness(_, _)
            | Expr::StrongFairness(_, _)
            | Expr::BoxAction(_, _)
            | Expr::DiamondAction(_, _)
    )
}

/// Whether `expr` primes a variable anywhere as written, also inside an `ENABLED`
/// and in the bodies of its `LET` operators, without following definitions: it
/// holds wherever [`contains_free_prime_ref`] holds for no definitions, and walks
/// `expr` once, without rewriting or copying its `LET`s.
pub(crate) fn contains_prime_syntactically(expr: &Expr) -> bool {
    let mut visited = Visits::default();
    refers_through_defs(
        expr,
        &Definitions::new(),
        &mut visited,
        &|e| matches!(e, Expr::Prime(_) | Expr::Unchanged(_)),
        Walk {
            substitutes_operators: false,
            lets: LetScope::Opaque,
            unknown_calls_match: false,
            operator_parameters_match: false,
            skips_enabled: false,
            skips_deferred: false,
            follows_definitions: true,
            asks_primes: false,
        },
    )
}

/// Calls `visit` on each of the expressions `expr` is made of, in the order they are
/// written, and not on what those are made of in turn.
pub(crate) fn for_each_part<'a>(expr: &'a Expr, visit: &mut dyn FnMut(&'a Expr)) {
    match expr {
        Expr::Lit(_)
        | Expr::Var(_)
        | Expr::Prime(_)
        | Expr::Unchanged(_)
        | Expr::OldValue
        | Expr::Unbounded(..)
        | Expr::Unparsed(_)
        | Expr::Any
        | Expr::EmptyBag
        | Expr::JavaTime
        | Expr::SystemTime => {}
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
        | Expr::Always(e)
        | Expr::Eventually(e)
        | Expr::EnabledOp(e)
        | Expr::RecordAccess(e, _)
        | Expr::TupleAccess(e, _)
        | Expr::ChooseUnbounded(_, e)
        | Expr::Lambda(_, e)
        | Expr::LabeledAction(_, e)
        | Expr::ReplacedConstant(_, e) => visit(e),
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
        | Expr::SqSubseteq(l, r)
        | Expr::LeadsTo(l, r)
        | Expr::CustomOp(_, l, r)
        | Expr::WeakFairness(l, r)
        | Expr::StrongFairness(l, r)
        | Expr::BoxAction(l, r)
        | Expr::DiamondAction(l, r)
        | Expr::Let(_, l, r)
        | Expr::Forall(_, l, r)
        | Expr::Exists(_, l, r)
        | Expr::Choose(_, l, r)
        | Expr::FnDef(_, l, r)
        | Expr::SetFilter(_, l, r)
        | Expr::SetMap(_, l, r) => {
            visit(l);
            visit(r);
        }
        Expr::If(a, b, c) | Expr::SubSeq(a, b, c) => {
            visit(a);
            visit(b);
            visit(c);
        }
        Expr::SetEnum(elems)
        | Expr::TupleLit(elems)
        | Expr::Cartesian(elems)
        | Expr::FnCall(_, elems)
        | Expr::TLCExt(_, elems)
        | Expr::Community(_, elems) => elems.iter().for_each(visit),
        Expr::RecordLit(fields) | Expr::RecordSet(fields) => {
            fields.iter().for_each(|(_, field)| visit(field));
        }
        Expr::MatchesTuple(value, _, _, later) => {
            visit(value);
            later.iter().for_each(|set| visit(set));
        }
        Expr::Except(base, updates) => {
            visit(base);
            for (path, value) in updates {
                path.iter().for_each(&mut *visit);
                visit(value);
            }
        }
        Expr::QualifiedCall(instance, _, args) => {
            visit(instance);
            args.iter().for_each(visit);
        }
        Expr::Case(branches) => {
            for (condition, value) in branches {
                visit(condition);
                visit(value);
            }
        }
        Expr::RandomConstant(_, instance, body) => {
            visit(instance);
            visit(body);
        }
        Expr::InstanceEnabled(bindings, action) => {
            bindings.iter().for_each(|(_, value)| visit(value));
            visit(action);
        }
    }
}

/// The names of the definitions and instances that `expr` may use. For an instance reached
/// through others, `I!J`, they are `I` and `I!J`.
pub(crate) fn used_names(expr: &Expr) -> BTreeSet<Arc<str>> {
    let names = RefCell::new(BTreeSet::new());
    visit_subexpressions(expr, &|part| {
        match part {
            Expr::Var(name)
            | Expr::Prime(name)
            | Expr::FnCall(name, _)
            | Expr::CustomOp(name, ..) => {
                names.borrow_mut().insert(name.clone());
            }
            Expr::Unchanged(used) => names.borrow_mut().extend(used.iter().cloned()),
            Expr::SelectSeq(_, operator) | Expr::SortSeq(_, operator) => {
                if let Expr::Var(name) = operator.as_ref() {
                    names.borrow_mut().insert(name.clone());
                }
            }
            Expr::QualifiedCall(instance, ..) => {
                let used = used_names(instance);
                let outer = used
                    .iter()
                    .flat_map(|name| name.match_indices('!').map(|(end, _)| name[..end].into()));
                let outer: Vec<Arc<str>> = outer.collect();
                names.borrow_mut().extend(used.into_iter().chain(outer));
            }
            _ => {}
        }
        false
    });
    names.into_inner()
}

/// The names `expr` itself refers to, as a value or as the operator of a call, without
/// those in the expressions it is made of.
pub(crate) fn names_of(expr: &Expr) -> &[Arc<str>] {
    match expr {
        Expr::Var(name) | Expr::Prime(name) | Expr::FnCall(name, _) | Expr::CustomOp(name, ..) => {
            std::slice::from_ref(name)
        }
        Expr::Unchanged(names) => names,
        _ => &[],
    }
}

/// Whether `visit` holds for some subexpression of `expr` as written, without
/// following definitions; it is called on each one until it does.
pub(crate) fn visit_subexpressions(expr: &Expr, visit: &dyn Fn(&Expr) -> bool) -> bool {
    refers_through_defs(
        expr,
        &Definitions::new(),
        &mut Visits::default(),
        visit,
        Walk {
            substitutes_operators: false,
            lets: LetScope::Opaque,
            unknown_calls_match: false,
            operator_parameters_match: false,
            skips_enabled: false,
            skips_deferred: false,
            follows_definitions: false,
            asks_primes: false,
        },
    )
}

/// Whether `expr` contains a temporal operator, directly or through the definitions
/// it calls.
pub(crate) fn reaches_temporal(expr: &Expr, defs: &Definitions) -> bool {
    let mut visited = Visits::default();
    refers_through_defs(
        expr,
        defs,
        &mut visited,
        &is_temporal_operator,
        Walk {
            substitutes_operators: true,
            lets: LetScope::Resolved,
            unknown_calls_match: true,
            operator_parameters_match: false,
            skips_enabled: false,
            skips_deferred: false,
            follows_definitions: true,
            asks_primes: false,
        },
    )
}

/// An argument that stands for an operator rather than a value: a `LAMBDA`, an
/// instance operator `M!Op`, or the name of an operator with parameters. Only
/// these are substituted into a called operator's body, since a value argument is
/// already walked where it is passed.
pub(super) fn is_operator_argument(arg: &Expr, defs: &Definitions) -> bool {
    match arg {
        Expr::Lambda(..) => true,
        Expr::QualifiedCall(_, _, args) => args.is_empty(),
        Expr::Var(name) => definition(defs, name).is_some_and(|found| !found.0.is_empty()),
        _ => false,
    }
}

/// Whether the operator passed as an argument satisfies `leaf` through its own
/// body: a `LAMBDA` or instance operator is walked as is, a named operator through
/// its definition, each at most once per path.
fn refers_through_operator(
    operator: &Expr,
    defs: &Definitions,
    visited: &mut Visits,
    leaf: &dyn Fn(&Expr) -> bool,
    scope: Walk,
) -> bool {
    match operator {
        Expr::Var(name) => match definition(defs, name).as_deref() {
            Some((_, body)) if visited.insert(name.clone()) => {
                let result = refers_through_defs(body, defs, visited, leaf, scope);
                visited.remove(name);
                result
            }
            _ => false,
        },
        _ => refers_through_defs(operator, defs, visited, leaf, scope),
    }
}

/// An operator's parameters and body.
pub(super) type Definition = (Vec<Arc<str>>, Arc<Expr>);

/// The definition `name` of `defs`, or one that `defs` lacks under the
/// [`instance_key`](crate::ast::instance_key) of a resolved instance: the body
/// of an instance's operator refers to the instance's other definitions by
/// those keys.
pub(super) fn definition<'a>(
    defs: &'a Definitions,
    name: &Arc<str>,
) -> Option<Cow<'a, Definition>> {
    if let Some(found) = defs.get(name) {
        return Some(Cow::Borrowed(found));
    }
    name.match_indices('.')
        .find_map(|(dot, _)| {
            super::global_state::RESOLVED_INSTANCES.with(|instances| {
                instances
                    .borrow()
                    .get(&name[..dot])
                    .and_then(|instance_defs| instance_defs.get(name).cloned())
            })
        })
        .map(Cow::Owned)
}

/// Whether some subexpression satisfies `leaf`, following zero-argument and
/// parameterized definitions (each name with the same operator arguments at most
/// once per path), and with
/// [`LetScope::Resolved`] the operators of enclosing `LET`s where they are called. A
/// call to an unknown operator counts as satisfying `leaf`. The choices inside an
/// [`Expr::RandomConstant`] are not offered to `leaf`, since they are the same for the
/// whole run.
fn refers_through_defs(
    expr: &Expr,
    defs: &Definitions,
    visited: &mut Visits,
    leaf: &dyn Fn(&Expr) -> bool,
    scope: Walk,
) -> bool {
    if leaf(expr) {
        return true;
    }
    match expr {
        Expr::Prime(_) | Expr::Unchanged(_) => false,
        Expr::EnabledOp(_) | Expr::InstanceEnabled(..) if scope.skips_enabled => false,
        Expr::Var(_) if !scope.follows_definitions => false,
        Expr::Var(name) if scope.skips_deferred && is_deferred_definition(name) => false,
        Expr::Var(name) => match definition(defs, name).as_deref() {
            Some((params, body)) if params.is_empty() => {
                if visited.explored(defs, name) || !visited.insert(name.clone()) {
                    return false;
                }
                let result = refers_through_defs(body, defs, visited, leaf, scope);
                visited.remove(name);
                if !result {
                    visited.mark_explored(defs, name.clone());
                }
                result
            }
            _ => false,
        },
        Expr::SortSeq(sequence, operator) | Expr::SelectSeq(sequence, operator) => {
            refers_through_defs(sequence, defs, visited, leaf, scope)
                || refers_through_applied(operator, defs, visited, leaf, scope)
        }
        Expr::Lit(_)
        | Expr::OldValue
        | Expr::Unbounded(..)
        | Expr::Unparsed(_)
        | Expr::Any
        | Expr::EmptyBag
        | Expr::JavaTime
        | Expr::SystemTime => false,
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
        | Expr::Always(e)
        | Expr::Eventually(e)
        | Expr::EnabledOp(e) => refers_through_defs(e, defs, visited, leaf, scope),
        Expr::InstanceEnabled(bindings, action) => {
            bindings
                .iter()
                .any(|(_, value)| refers_through_defs(value, defs, visited, leaf, scope))
                || refers_through_defs(action, defs, visited, leaf, scope)
        }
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
        | Expr::BagIn(l, r)
        | Expr::BagAdd(l, r)
        | Expr::BagSub(l, r)
        | Expr::BagOfAll(l, r)
        | Expr::CopiesIn(l, r)
        | Expr::SqSubseteq(l, r)
        | Expr::LeadsTo(l, r) => {
            refers_through_defs(l, defs, visited, leaf, scope)
                || refers_through_defs(r, defs, visited, leaf, scope)
        }
        Expr::If(c, t, e) | Expr::SubSeq(c, t, e) => {
            refers_through_defs(c, defs, visited, leaf, scope)
                || refers_through_defs(t, defs, visited, leaf, scope)
                || refers_through_defs(e, defs, visited, leaf, scope)
        }
        Expr::Forall(_, d, b)
        | Expr::Exists(_, d, b)
        | Expr::Choose(_, d, b)
        | Expr::FnDef(_, d, b)
        | Expr::SetFilter(_, d, b)
        | Expr::SetMap(_, d, b) => {
            refers_through_defs(d, defs, visited, leaf, scope)
                || refers_through_defs(b, defs, visited, leaf, scope)
        }
        Expr::ChooseUnbounded(_, b) => refers_through_defs(b, defs, visited, leaf, scope),
        Expr::SetEnum(elems) | Expr::TupleLit(elems) | Expr::Cartesian(elems) => elems
            .iter()
            .any(|e| refers_through_defs(e, defs, visited, leaf, scope)),
        Expr::RecordLit(fields) | Expr::RecordSet(fields) => fields
            .iter()
            .any(|(_, e)| refers_through_defs(e, defs, visited, leaf, scope)),
        Expr::RecordAccess(r, _) | Expr::TupleAccess(r, _) => {
            refers_through_defs(r, defs, visited, leaf, scope)
        }
        Expr::MatchesTuple(value, _, _, later) => {
            refers_through_defs(value, defs, visited, leaf, scope)
                || later
                    .iter()
                    .any(|e| refers_through_defs(e, defs, visited, leaf, scope))
        }
        Expr::Except(b, u) => {
            refers_through_defs(b, defs, visited, leaf, scope)
                || u.iter().any(|(path, val)| {
                    path.iter()
                        .any(|p| refers_through_defs(p, defs, visited, leaf, scope))
                        || refers_through_defs(val, defs, visited, leaf, scope)
                })
        }
        Expr::CustomOp(name, l, r) if scope.skips_enabled => {
            refers_through_defs(&infix_call(name, l, r), defs, visited, leaf, scope)
        }
        Expr::FnCall(name, args) if scope.skips_enabled => match defs.get(name) {
            Some((params, body))
                if params.len() == args.len()
                    && !visited.contains(name)
                    && !params.iter().any(|param| defs.contains_key(param))
                    && !args.iter().any(|arg| is_operator_argument(arg, defs)) =>
            {
                let referring: Vec<(Arc<str>, Expr)> = params
                    .iter()
                    .zip(args)
                    .filter(|(_, arg)| refers_through_defs(arg, defs, visited, leaf, scope))
                    .map(|(param, _)| (param.clone(), primed_and_temporal()))
                    .collect();
                let names: Vec<&Arc<str>> = referring.iter().map(|(param, _)| param).collect();
                let key: Arc<str> = format!("{name}{names:?}").into();
                if visited.explored(defs, &key) {
                    return false;
                }
                visited.insert(name.clone());
                let result = if referring.is_empty() {
                    refers_through_defs(body, defs, visited, leaf, scope)
                } else {
                    let body = crate::substitution::substitute_expr(body, &referring);
                    refers_through_defs(&body, defs, visited, leaf, scope)
                };
                visited.remove(name);
                if !result {
                    visited.mark_explored(defs, key);
                }
                result
            }
            Some((params, body)) if params.len() == args.len() && !visited.contains(name) => {
                visited.insert(name.clone());
                let subs: Vec<(Arc<str>, Expr)> =
                    params.iter().cloned().zip(args.iter().cloned()).collect();
                let result = refers_through_defs(
                    &crate::substitution::substitute_expr(body, &subs),
                    defs,
                    visited,
                    leaf,
                    scope,
                );
                visited.remove(name);
                result
            }
            _ => args
                .iter()
                .any(|a| refers_through_defs(a, defs, visited, leaf, scope)),
        },
        Expr::FnCall(name, args) => {
            refers_through_call(name, args.iter(), defs, visited, leaf, scope)
        }
        Expr::CustomOp(_, l, r) if scope.asks_primes => {
            refers_through_defs(l, defs, visited, leaf, scope)
                || refers_through_defs(r, defs, visited, leaf, scope)
        }
        Expr::CustomOp(name, l, r) => {
            let args = [l.as_ref(), r.as_ref()];
            refers_through_call(name, args.into_iter(), defs, visited, leaf, scope)
        }
        Expr::QualifiedCall(instance_expr, op, args) => {
            let instance_args = match instance_expr.as_ref() {
                Expr::FnCall(_, instance_args) => instance_args.as_slice(),
                _ => &[],
            };
            if instance_args
                .iter()
                .chain(args)
                .any(|a| refers_through_defs(a, defs, visited, leaf, scope))
            {
                return true;
            }
            if !scope.follows_definitions {
                return false;
            }
            if args.iter().any(|a| {
                is_operator_argument(a, defs)
                    && refers_through_operator(a, defs, visited, leaf, scope)
            }) {
                return true;
            }
            match instance_expr.as_ref() {
                Expr::Var(instance_name) => {
                    let Some((_, (_, body))) = instance_operator(instance_expr, op) else {
                        return scope.unknown_calls_match;
                    };
                    let marker: Arc<str> = Arc::from(format!("{instance_name}!{op}"));
                    if !visited.insert(marker.clone()) {
                        return false;
                    }
                    let result = refers_through_defs(&body, defs, visited, leaf, scope);
                    visited.remove(&marker);
                    result
                }
                _ => scope.unknown_calls_match,
            }
        }
        Expr::Community(operator, args) if operator.applies_first_argument() => {
            let (applied, rest) = args.split_at(args.len().min(1));
            applied
                .iter()
                .any(|a| refers_through_applied(a, defs, visited, leaf, scope))
                || rest
                    .iter()
                    .any(|a| refers_through_defs(a, defs, visited, leaf, scope))
        }
        Expr::TLCExt(_, args) | Expr::Community(_, args) => args
            .iter()
            .any(|a| refers_through_defs(a, defs, visited, leaf, scope)),
        Expr::Lambda(_, body) => refers_through_defs(body, defs, visited, leaf, scope),
        Expr::Let(name, binding, body) => match parameterized_let_op(binding) {
            Some((params, op_body)) if scope.lets == LetScope::Resolved => {
                let mut with_local = defs.clone();
                with_local.insert(name.clone(), (params, Arc::new(op_body.clone())));
                let result = refers_through_defs(body, &with_local, visited, leaf, scope);
                visited.leave_scope(&with_local);
                result
            }
            None if scope.lets == LetScope::Resolved
                && let Expr::Var(operator) = binding.as_ref()
                && let Some(operator) =
                    definition(defs, operator).filter(|found| !found.0.is_empty()) =>
            {
                let mut with_local = defs.clone();
                with_local.insert(name.clone(), operator.into_owned());
                let result = refers_through_defs(body, &with_local, visited, leaf, scope);
                visited.leave_scope(&with_local);
                result
            }
            None if scope.skips_enabled => refers_through_defs(
                &crate::substitution::substitute_expr(body, &[(name.clone(), (**binding).clone())]),
                defs,
                visited,
                leaf,
                scope,
            ),
            _ => {
                refers_through_defs(binding, defs, visited, leaf, scope)
                    || refers_through_defs(body, defs, visited, leaf, scope)
            }
        },
        Expr::Case(branches) => branches.iter().any(|(c, r)| {
            refers_through_defs(c, defs, visited, leaf, scope)
                || refers_through_defs(r, defs, visited, leaf, scope)
        }),
        Expr::LabeledAction(_, a) | Expr::ReplacedConstant(_, a) => {
            refers_through_defs(a, defs, visited, leaf, scope)
        }
        Expr::RandomConstant(_, _, body) => {
            let leaf = |part: &Expr| !matches!(part, Expr::RandomElement(_)) && leaf(part);
            refers_through_defs(body, defs, &mut visited.with_other_leaf(), &leaf, scope)
        }
        Expr::WeakFairness(a, b)
        | Expr::StrongFairness(a, b)
        | Expr::BoxAction(a, b)
        | Expr::DiamondAction(a, b) => {
            refers_through_defs(a, defs, visited, leaf, scope)
                || refers_through_defs(b, defs, visited, leaf, scope)
        }
    }
}

/// [`refers_through_defs`] for `operator`, a `LAMBDA` or the name of an operator that a
/// built-in one applies.
fn refers_through_applied(
    operator: &Expr,
    defs: &Definitions,
    visited: &mut Visits,
    leaf: &dyn Fn(&Expr) -> bool,
    scope: Walk,
) -> bool {
    let Expr::Var(name) = operator else {
        return refers_through_defs(operator, defs, visited, leaf, scope);
    };
    match definition(defs, name).as_deref() {
        Some((params, body)) if !params.is_empty() => {
            if !visited.insert(name.clone()) {
                return false;
            }
            let result = refers_through_defs(body, defs, visited, leaf, scope);
            visited.remove(name);
            result
        }
        Some(_) => refers_through_defs(operator, defs, visited, leaf, scope),
        None => {
            scope.operator_parameters_match
                || (scope.unknown_calls_match && crate::parser::builtin_arity(name).is_none())
        }
    }
}

/// [`refers_through_defs`] for the call of `name` with `args`.
fn refers_through_call<'a>(
    name: &Arc<str>,
    args: impl ExactSizeIterator<Item = &'a Expr> + Clone,
    defs: &Definitions,
    visited: &mut Visits,
    leaf: &dyn Fn(&Expr) -> bool,
    scope: Walk,
) -> bool {
    if args
        .clone()
        .any(|a| refers_through_defs(a, defs, visited, leaf, scope))
    {
        return true;
    }
    if !scope.follows_definitions {
        return false;
    }
    match definition(defs, name).as_deref() {
        Some((params, body)) => {
            let operators: Vec<(Arc<str>, Expr)> =
                if scope.substitutes_operators && params.len() == args.len() {
                    params
                        .iter()
                        .zip(args)
                        .filter(|(_, arg)| is_operator_argument(arg, defs))
                        .map(|(param, arg)| (param.clone(), arg.clone()))
                        .collect()
                } else {
                    Vec::new()
                };
            let key: Arc<str> =
                format!("{name}@{:p}{operators:?}", std::ptr::from_ref(defs)).into();
            if visited.contains(&key) || visited.explored(defs, &key) {
                return false;
            }
            if visited.contains(name) && calls_itself(name, body, defs) {
                return operators.iter().any(|(_, operator)| {
                    refers_through_operator(operator, defs, visited, leaf, scope)
                });
            }
            let entered = visited.insert(name.clone());
            visited.insert(key.clone());
            let result = if operators.is_empty() {
                refers_through_defs(body, defs, visited, leaf, scope)
            } else {
                refers_through_defs(
                    &crate::substitution::substitute_expr(body, &operators),
                    defs,
                    visited,
                    leaf,
                    scope,
                )
            };
            visited.remove(&key);
            if entered {
                visited.remove(name);
            }
            if !result {
                visited.mark_explored(defs, key);
            }
            result
        }
        None => scope.unknown_calls_match,
    }
}

/// Stands for an argument that refers to a primed variable or a temporal operator where
/// a walk only asks whether the operator uses that argument.
fn primed_and_temporal() -> Expr {
    Expr::Always(Box::new(Expr::Prime("x".into())))
}

/// The application of a user-defined infix operator as the call it is.
pub(crate) fn infix_call(name: &Arc<str>, left: &Expr, right: &Expr) -> Expr {
    Expr::FnCall(name.clone(), vec![left.clone(), right.clone()])
}

pub(crate) fn collect_conjuncts(expr: &Expr) -> Vec<&Expr> {
    match expr {
        Expr::And(l, r) => {
            let mut result = collect_conjuncts(l);
            result.extend(collect_conjuncts(r));
            result
        }
        _ => vec![expr],
    }
}

/// Whether `name` occurs free in `expr`. [`OLD_VALUE`] is a name too: `@` refers to
/// it, and each value of an `EXCEPT` binds it.
pub(crate) fn expr_references(expr: &Expr, name: &Arc<str>) -> bool {
    refers_to_name(expr, name, false)
}

/// Whether `expr` refers to `name`, as a value or as the operator of a call, so that a
/// binder of `name` around `expr` would capture it.
pub(crate) fn mentions(expr: &Expr, name: &Arc<str>) -> bool {
    refers_to_name(expr, name, true)
}

/// Whether `instance`, the one of a call `I!Op`, is a copy of a `LET` instance that reads
/// `name` instead of another name.
fn reads_through_copy(instance: &Expr, name: &Arc<str>) -> bool {
    match instance {
        Expr::Var(alias) | Expr::FnCall(alias, _) if names_let_instance(instance) => {
            crate::substitution::names_given_to_instance(alias).any(|given| given == &**name)
        }
        _ => false,
    }
}

fn refers_to_name(expr: &Expr, name: &Arc<str>, counts_calls: bool) -> bool {
    match expr {
        Expr::Var(n) => n == name,
        Expr::OldValue => **name == *OLD_VALUE,
        Expr::Lit(_)
        | Expr::Prime(_)
        | Expr::Unbounded(..)
        | Expr::Unparsed(_)
        | Expr::Any
        | Expr::EmptyBag
        | Expr::JavaTime
        | Expr::SystemTime
        | Expr::Unchanged(_) => false,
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
        | Expr::Always(e)
        | Expr::Eventually(e)
        | Expr::EnabledOp(e) => refers_to_name(e, name, counts_calls),
        Expr::InstanceEnabled(bindings, action) => {
            bindings
                .iter()
                .any(|(_, value)| refers_to_name(value, name, counts_calls))
                || refers_to_name(action, name, counts_calls)
        }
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
        | Expr::SqSubseteq(l, r)
        | Expr::LeadsTo(l, r) => {
            refers_to_name(l, name, counts_calls) || refers_to_name(r, name, counts_calls)
        }
        Expr::If(c, t, e) | Expr::SubSeq(c, t, e) => {
            refers_to_name(c, name, counts_calls)
                || refers_to_name(t, name, counts_calls)
                || refers_to_name(e, name, counts_calls)
        }
        Expr::Forall(v, d, b)
        | Expr::Exists(v, d, b)
        | Expr::Choose(v, d, b)
        | Expr::FnDef(v, d, b)
        | Expr::SetFilter(v, d, b)
        | Expr::SetMap(v, d, b) => {
            refers_to_name(d, name, counts_calls)
                || (v != name && refers_to_name(b, name, counts_calls))
        }
        Expr::CustomOp(operator, l, r) => {
            (counts_calls && operator == name)
                || refers_to_name(l, name, counts_calls)
                || refers_to_name(r, name, counts_calls)
        }
        Expr::ChooseUnbounded(v, b) => v != name && refers_to_name(b, name, counts_calls),
        Expr::SetEnum(elems) | Expr::TupleLit(elems) | Expr::Cartesian(elems) => {
            elems.iter().any(|e| refers_to_name(e, name, counts_calls))
        }
        Expr::RecordLit(fields) | Expr::RecordSet(fields) => fields
            .iter()
            .any(|(_, e)| refers_to_name(e, name, counts_calls)),
        Expr::RecordAccess(r, _) | Expr::TupleAccess(r, _) => refers_to_name(r, name, counts_calls),
        Expr::MatchesTuple(value, _, _, later) => {
            refers_to_name(value, name, counts_calls)
                || later.iter().any(|e| refers_to_name(e, name, counts_calls))
        }
        Expr::Except(b, u) => {
            refers_to_name(b, name, counts_calls)
                || u.iter().any(|(path, val)| {
                    path.iter().any(|p| refers_to_name(p, name, counts_calls))
                        || (**name != *OLD_VALUE && refers_to_name(val, name, counts_calls))
                })
        }
        Expr::FnCall(callee, _) if counts_calls && callee == name => true,
        Expr::FnCall(_, args) | Expr::TLCExt(_, args) | Expr::Community(_, args) => {
            args.iter().any(|a| refers_to_name(a, name, counts_calls))
        }
        Expr::QualifiedCall(instance, _, args) => {
            refers_to_name(instance, name, counts_calls)
                || reads_through_copy(instance, name)
                || args.iter().any(|a| refers_to_name(a, name, counts_calls))
        }
        Expr::Lambda(params, body) => {
            !params.contains(name) && refers_to_name(body, name, counts_calls)
        }
        Expr::Let(v, binding, body) => {
            let in_binding = match parameterized_let_op(binding) {
                Some((params, operator)) => {
                    !params.contains(name) && refers_to_name(operator, name, counts_calls)
                }
                None => refers_to_name(binding, name, counts_calls),
            };
            in_binding || (v != name && refers_to_name(body, name, counts_calls))
        }
        Expr::Case(branches) => branches.iter().any(|(c, r)| {
            refers_to_name(c, name, counts_calls) || refers_to_name(r, name, counts_calls)
        }),
        Expr::LabeledAction(_, a) | Expr::ReplacedConstant(_, a) => {
            refers_to_name(a, name, counts_calls)
        }
        Expr::RandomConstant(_, instance, body) => {
            refers_to_name(instance, name, counts_calls) || refers_to_name(body, name, counts_calls)
        }
        Expr::WeakFairness(a, b)
        | Expr::StrongFairness(a, b)
        | Expr::BoxAction(a, b)
        | Expr::DiamondAction(a, b) => {
            refers_to_name(a, name, counts_calls) || refers_to_name(b, name, counts_calls)
        }
    }
}

pub(crate) fn expr_contains(haystack: &Expr, needle: &Expr) -> bool {
    if haystack == needle {
        return true;
    }
    match haystack {
        Expr::Lit(_)
        | Expr::Var(_)
        | Expr::Prime(_)
        | Expr::OldValue
        | Expr::Unbounded(..)
        | Expr::Unparsed(_)
        | Expr::Any
        | Expr::EmptyBag
        | Expr::JavaTime
        | Expr::SystemTime
        | Expr::Unchanged(_) => false,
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
        | Expr::Always(e)
        | Expr::Eventually(e)
        | Expr::EnabledOp(e) => expr_contains(e, needle),
        Expr::InstanceEnabled(bindings, action) => {
            bindings
                .iter()
                .any(|(_, value)| expr_contains(value, needle))
                || expr_contains(action, needle)
        }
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
        | Expr::SqSubseteq(l, r)
        | Expr::LeadsTo(l, r) => expr_contains(l, needle) || expr_contains(r, needle),
        Expr::If(c, t, e) | Expr::SubSeq(c, t, e) => {
            expr_contains(c, needle) || expr_contains(t, needle) || expr_contains(e, needle)
        }
        Expr::Forall(_, d, b)
        | Expr::Exists(_, d, b)
        | Expr::Choose(_, d, b)
        | Expr::FnDef(_, d, b)
        | Expr::SetFilter(_, d, b)
        | Expr::SetMap(_, d, b)
        | Expr::CustomOp(_, d, b) => expr_contains(d, needle) || expr_contains(b, needle),
        Expr::ChooseUnbounded(_, b) => expr_contains(b, needle),
        Expr::SetEnum(elems) | Expr::TupleLit(elems) | Expr::Cartesian(elems) => {
            elems.iter().any(|e| expr_contains(e, needle))
        }
        Expr::RecordLit(fields) | Expr::RecordSet(fields) => {
            fields.iter().any(|(_, e)| expr_contains(e, needle))
        }
        Expr::RecordAccess(r, _) | Expr::TupleAccess(r, _) => expr_contains(r, needle),
        Expr::MatchesTuple(value, _, _, later) => {
            expr_contains(value, needle) || later.iter().any(|e| expr_contains(e, needle))
        }
        Expr::Except(b, u) => {
            expr_contains(b, needle)
                || u.iter().any(|(path, val)| {
                    path.iter().any(|p| expr_contains(p, needle)) || expr_contains(val, needle)
                })
        }
        Expr::FnCall(_, args)
        | Expr::QualifiedCall(_, _, args)
        | Expr::TLCExt(_, args)
        | Expr::Community(_, args) => args.iter().any(|a| expr_contains(a, needle)),
        Expr::Lambda(_, body) => expr_contains(body, needle),
        Expr::Let(_, binding, body) => {
            expr_contains(binding, needle) || expr_contains(body, needle)
        }
        Expr::Case(branches) => branches
            .iter()
            .any(|(c, r)| expr_contains(c, needle) || expr_contains(r, needle)),
        Expr::LabeledAction(_, a)
        | Expr::ReplacedConstant(_, a)
        | Expr::RandomConstant(_, _, a) => expr_contains(a, needle),
        Expr::WeakFairness(a, b)
        | Expr::StrongFairness(a, b)
        | Expr::BoxAction(a, b)
        | Expr::DiamondAction(a, b) => expr_contains(a, needle) || expr_contains(b, needle),
    }
}

#[cfg(test)]
mod prime_ref_tests {
    use super::{contains_free_prime_ref, contains_prime_ref};
    use crate::ast::{Expr, Value};
    use crate::eval::Definitions;
    use std::sync::Arc;

    fn v(name: &str) -> Expr {
        Expr::Var(Arc::from(name))
    }
    fn prime(name: &str) -> Expr {
        Expr::Prime(Arc::from(name))
    }
    fn call(name: &str, args: Vec<Expr>) -> Expr {
        Expr::FnCall(Arc::from(name), args)
    }
    fn defs(entries: Vec<(&str, Vec<&str>, Expr)>) -> Definitions {
        entries
            .into_iter()
            .map(|(n, ps, body)| {
                (
                    Arc::from(n),
                    (ps.into_iter().map(Arc::from).collect(), Arc::new(body)),
                )
            })
            .collect()
    }

    #[test]
    fn operator_applied_to_a_prime_argument_has_a_prime() {
        let d = defs(vec![(
            "IsTwice",
            vec!["a"],
            Expr::Eq(Box::new(v("a")), Box::new(Expr::Lit(Value::Int(0)))),
        )]);
        assert!(contains_prime_ref(&call("IsTwice", vec![prime("y")]), &d));
    }

    #[test]
    fn operator_applied_to_nonprime_arguments_is_prime_free() {
        let d = defs(vec![(
            "IsTwice",
            vec!["a"],
            Expr::Eq(Box::new(v("a")), Box::new(Expr::Lit(Value::Int(0)))),
        )]);
        assert!(!contains_prime_ref(
            &call("IsTwice", vec![Expr::Lit(Value::Int(1))]),
            &d
        ));
    }

    #[test]
    fn operator_with_a_primed_body_has_a_prime() {
        let d = defs(vec![("UsesPrime", vec![], prime("x"))]);
        assert!(contains_prime_ref(&call("UsesPrime", vec![]), &d));
    }

    #[test]
    fn a_recursive_operator_applied_to_a_prime_has_a_prime() {
        let d = defs(vec![(
            "Sum",
            vec!["n"],
            Expr::If(
                Box::new(Expr::Eq(
                    Box::new(v("n")),
                    Box::new(Expr::Lit(Value::Int(0))),
                )),
                Box::new(Expr::Lit(Value::Int(0))),
                Box::new(call("Sum", vec![v("n")])),
            ),
        )]);
        assert!(contains_prime_ref(&call("Sum", vec![prime("x")]), &d));
    }

    #[test]
    fn a_prime_reaching_enabled_through_an_argument_is_bound() {
        let d = defs(vec![("En", vec!["a"], Expr::EnabledOp(Box::new(v("a"))))]);
        let action = Expr::Eq(Box::new(prime("x")), Box::new(v("x")));
        assert!(!contains_free_prime_ref(&call("En", vec![action]), &d));
    }

    #[test]
    fn an_instance_operator_is_read_while_a_copy_of_a_let_instance_is_made() {
        let name = |text: &str| -> Arc<str> { text.into() };
        let call = |instance: &str| {
            Expr::QualifiedCall(Box::new(Expr::Var(name(instance))), name("Op"), Vec::new())
        };
        let operator = |body: Expr| Definitions::from([(name("Op"), (Vec::new(), Arc::new(body)))]);
        let outer = Expr::Let(
            name("q$1"),
            Box::new(Expr::Var(name("q"))),
            Box::new(call("M@P@0")),
        );
        crate::eval::set_resolved_instances(std::collections::BTreeMap::from([
            (name("I"), operator(outer)),
            (name("M@P@0"), operator(Expr::Var(name("q$1")))),
        ]));
        let is_primed = contains_free_prime_ref(&call("I"), &Definitions::new());
        crate::eval::clear_resolved_instances();
        assert!(!is_primed);
    }

    #[test]
    fn a_prime_in_a_nested_recursive_call_is_free() {
        let d = defs(vec![(
            "Plus",
            vec!["a", "b"],
            Expr::If(
                Box::new(Expr::Eq(
                    Box::new(v("b")),
                    Box::new(Expr::Lit(Value::Int(0))),
                )),
                Box::new(v("a")),
                Box::new(call("Plus", vec![v("a"), v("b")])),
            ),
        )]);
        let zero = Expr::Lit(Value::Int(0));
        let inner = call("Plus", vec![prime("x"), zero.clone()]);
        assert!(contains_free_prime_ref(&inner, &d));
        assert!(contains_free_prime_ref(
            &call("Plus", vec![inner, zero]),
            &d
        ));
    }

    #[test]
    fn an_unresolved_operator_is_over_approximated() {
        assert!(contains_prime_ref(
            &call("Mystery", vec![Expr::Lit(Value::Int(1))]),
            &Definitions::new()
        ));
    }
}

#[cfg(test)]
mod enabled_reads_tests {
    use super::enabled_reads;
    use crate::ast::{Expr, Value};
    use crate::eval::Definitions;
    use std::sync::Arc;
    use std::sync::mpsc;
    use std::time::Duration;

    const DEPTH: usize = 40;

    fn a() -> Expr {
        Expr::Var(Arc::from("a"))
    }

    fn unread() -> Expr {
        Expr::Eq(Box::new(a()), Box::new(Expr::Lit(Value::Int(0))))
    }

    fn read() -> Expr {
        Expr::EnabledOp(Box::new(unread()))
    }

    fn call_chain(last: Expr) -> (Expr, Definitions) {
        let op = |k: usize| Arc::<str>::from(format!("Op{k}"));
        let call = |k: usize| Expr::FnCall(op(k), vec![a()]);
        let defs = (1..=DEPTH)
            .map(|k| {
                let body = if k == DEPTH {
                    last.clone()
                } else {
                    Expr::Or(Box::new(call(k + 1)), Box::new(call(k + 1)))
                };
                (op(k), (vec![Arc::from("a")], Arc::new(body)))
            })
            .collect();
        (call(1), defs)
    }

    fn let_chain(last: Expr) -> (Expr, Definitions) {
        let body = (0..DEPTH).fold(last, |body, _| {
            Expr::Let(Arc::from("a"), Box::new(a()), Box::new(body))
        });
        (body, Definitions::new())
    }

    fn read_within_a_second(build: fn(Expr) -> (Expr, Definitions), last: Expr) -> Option<bool> {
        let (sender, receiver) = mpsc::channel();
        std::thread::spawn(move || {
            let (body, defs) = build(last);
            sender
                .send(enabled_reads(&body, &Arc::from("a"), &defs))
                .ok();
        });
        receiver.recv_timeout(Duration::from_secs(1)).ok()
    }

    #[test]
    fn a_chain_of_shared_calls_is_walked_once_per_parameter() {
        assert_eq!(read_within_a_second(call_chain, unread()), Some(false));
        assert_eq!(read_within_a_second(call_chain, read()), Some(true));
    }

    #[test]
    fn a_chain_of_lets_rebinding_the_name_is_walked_once() {
        assert_eq!(read_within_a_second(let_chain, unread()), Some(false));
        assert_eq!(read_within_a_second(let_chain, read()), Some(true));
    }
}

#[cfg(test)]
mod prime_search_tests {
    use super::*;

    /// `LET K1(q1) == LET K2(q2) == ... IN K2(q1) IN K1(y)`, `depth` deep.
    fn nested_operators(depth: usize) -> Expr {
        let operator = |level: usize| -> Arc<str> { Arc::from(format!("K{level}")) };
        let parameter = |level: usize| -> Arc<str> { Arc::from(format!("q{level}")) };
        let innermost = Expr::Lt(
            Box::new(Expr::Var(parameter(depth))),
            Box::new(Expr::Lit(Value::Int(9))),
        );
        (1..=depth).rev().fold(innermost, |body, level| {
            let argument = Expr::Var(parameter(level - 1));
            Expr::Let(
                operator(level),
                Box::new(crate::substitution::let_binding(&Expr::Lambda(
                    vec![parameter(level)],
                    Box::new(body),
                ))),
                Box::new(Expr::FnCall(operator(level), vec![argument])),
            )
        })
    }

    #[test]
    fn operators_in_operators_are_looked_at_once_each() {
        let defs = Definitions::new();
        let search = PrimeSearch::new(&defs, true);
        let step = Expr::And(
            Box::new(nested_operators(8)),
            Box::new(Expr::Prime(Arc::from("a"))),
        );
        assert!(!search.finds(&step, &[Arc::from("q0")]));
        let followed = search.followed.borrow().len();
        assert!(followed <= 32, "{followed} names followed");
    }
}
