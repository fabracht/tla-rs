//! Refinement checking: verify `Spec => Alias!Spec` for a non-parameterized
//! `INSTANCE` alias.
//!
//! The abstract module reached through `Alias == INSTANCE M WITH v <- mapping`
//! keeps its `Init`/`Next` as ordinary definitions with the refinement mapping
//! substituted (primes pushed through the mapping too), so `Alias!Init` and
//! `Alias!Next` evaluate directly against a concrete state's environment. This
//! module wires those evaluations into the concrete BFS as a transition
//! invariant: every initial state's abstract image must satisfy the abstract
//! `Init`, and every concrete transition must satisfy the abstract `Next` or
//! leave the abstract image unchanged (a stutter step the abstract spec cannot
//! observe).

use std::collections::BTreeSet;
use std::sync::Arc;

use crate::ast::{Env, Expr, Spec, State, Value, infix_symbol};
use crate::eval::{
    Definitions, EvalError, StateReads, Use, after_step_from, calls_instance, eval, first_used,
    resolved_abstract_state, resolved_instance_def_names, state_reads,
};
use crate::intern::primed_name;
use crate::level::{Level, LevelAnalysis};
use crate::substitution::substitute_expr;

/// A module name prefix — an all-uppercase run, or a name ending in `_` — as the
/// parser uses to recognise `<Prefix>Init` / `<Prefix>Next`. The [key](crate::ast::instance_key)
/// under which an instance has a definition a second time has none.
fn is_module_prefix(s: &str) -> bool {
    let is_name = s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    !s.is_empty() && (s.chars().all(|c| c.is_ascii_uppercase()) || is_name && s.ends_with('_'))
}

fn is_init_name(name: &str) -> bool {
    name == "Init" || (name.ends_with("Init") && is_module_prefix(&name[..name.len() - 4]))
}

fn is_next_name(name: &str) -> bool {
    name == "Next" || (name.ends_with("Next") && is_module_prefix(&name[..name.len() - 4]))
}

/// Whether [`select_op`] can take `name` of `definitions` for the abstract `Init` or `Next`.
fn may_select(definitions: &Definitions, name: &str) -> bool {
    let is_predicate = |name: &str| {
        let definition = definitions.get(name);
        definition.is_some_and(|(params, _)| params.is_empty())
    };
    let is_exact = |canonical: &str| name == canonical || !is_predicate(canonical);
    let is_chosen =
        is_init_name(name) && is_exact("Init") || is_next_name(name) && is_exact("Next");
    is_chosen && is_predicate(name)
}

/// The names that an abstract module has a state in: what the instance gives them can change in a
/// step. A constant of the module is one because the instance can give it a changing expression.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AbstractState {
    pub variables: Vec<Arc<str>>,
    pub constants: Vec<Arc<str>>,
    /// The constants with parameters.
    pub operators: Vec<Arc<str>>,
    /// The definitions of the spec that the cfg puts in place of one that the `Next` of the module
    /// uses. Those that a nested module uses are in `around`.
    pub replacements: Vec<Arc<str>>,
    /// What a nested module uses of the modules around it: variables, constants, definitions and
    /// operators of instances. The variables that these read are the ones that it sees there.
    pub around: Vec<Expr>,
}

/// The definitions of an abstract module that can be its `Init` or `Next`.
pub(crate) fn abstract_predicates(definitions: &Definitions) -> Vec<Arc<str>> {
    let names = definitions.keys();
    names
        .filter(|name| may_select(definitions, name))
        .cloned()
        .collect()
}

/// Those of `predicates`, which can be the `Init` or the `Next`, that can be the `Next`.
pub(crate) fn abstract_steps(predicates: &[Arc<str>]) -> Vec<Arc<str>> {
    let steps = predicates.iter().filter(|name| is_next_name(name));
    steps.cloned().collect()
}

/// The state of an abstract `module` whose `Init` and `Next` use `used`, and whose `Next` uses
/// `used_by_next`: the variables it declares, the constants it declares that are used, the
/// replacements by the cfg that `Next` uses, and what is used around it.
pub(crate) fn abstract_state(
    module: &Spec,
    used: BTreeSet<Use>,
    used_by_next: &BTreeSet<Use>,
) -> AbstractState {
    let scope = module.nested.as_ref();
    let is_own = |name: &Arc<str>| scope.is_none_or(|scope| !scope.captured.contains(name));
    let mut constants = Vec::new();
    let mut replacements = Vec::new();
    let mut around = Vec::new();
    for used in used {
        let declares = |names: &[Arc<str>]| {
            used.instance.is_none() && names.contains(&used.name) && is_own(&used.name)
        };
        if declares(&module.constants) {
            constants.push(used.name);
        } else if declares(&module.vars) {
            continue;
        } else if scope.is_some() {
            around.push(used.expr());
        } else if used_by_next.contains(&used) {
            replacements.push(used.name);
        }
    }
    let (operators, constants) = constants.into_iter().partition(|name| {
        module.constant_operators.contains_key(name) || infix_symbol(name).is_some()
    });
    let variables = module.vars.iter().filter(|name| is_own(name));
    AbstractState {
        variables: variables.cloned().collect(),
        constants,
        operators,
        replacements,
        around,
    }
}

/// Pick the abstract module's `Init`/`Next` operator: prefer the exact canonical
/// name, else the unique `<Prefix>Init`/`<Prefix>Next`. Ambiguity (several
/// matches, none exactly canonical) is an error rather than an alphabetical guess.
fn select_op(
    names: &[Arc<str>],
    canonical: &str,
    is_match: impl Fn(&str) -> bool,
    alias: &Arc<str>,
) -> Result<Arc<str>, String> {
    if let Some(name) = names.iter().find(|n| n.as_ref() == canonical) {
        return Ok(name.clone());
    }
    let mut matches = names.iter().filter(|n| is_match(n));
    match (matches.next(), matches.next()) {
        (Some(only), None) => Ok(only.clone()),
        (None, _) => Err(format!(
            "--check-refinement: the abstract module of `{alias}` has no {canonical} definition"
        )),
        (Some(_), Some(_)) => Err(format!(
            "--check-refinement: the abstract module of `{alias}` has more than one \
             {canonical}-like definition; name the intended one exactly `{canonical}`"
        )),
    }
}

/// A resolved refinement target: the abstract `Init`/`Next` operators reached
/// through `alias`, and the refinement mapping used to detect stutter steps.
///
/// `mapping` covers *every* abstract variable ([`AbstractState`]), not only the `WITH` clauses: an
/// abstract variable omitted from `WITH` takes TLA+'s implicit same-name
/// substitution (abstract `v` ← concrete `v`), and a stutter must hold the whole
/// abstract image fixed, so those implicit identity mappings must be compared too.
/// `constants` are those for which the instance has an expression that can change. One counts in
/// a step that changes what its expression reads, and so does a definition that the cfg puts in
/// place of one that the abstract `Next` uses ([`Replacements::that_change`]).
pub struct RefinementSpec {
    alias: Arc<str>,
    init_name: Arc<str>,
    next_name: Arc<str>,
    mapping: Vec<Expr>,
    constants: Vec<ChangingConstant>,
}

/// A constant of the abstract module that the instance gives an expression that can change, or a
/// definition that can change and replaces one of the module.
struct ChangingConstant {
    name: Arc<str>,
    is_replacement: bool,
    /// `None` for one with parameters, which has no value to compare.
    given: Option<Expr>,
    reads: StateReads,
    /// For a replacement that reaches a prime: what is compared when it has no value in a state,
    /// which makes it an action.
    otherwise: Option<Vec<ChangingConstant>>,
}

/// The definitions of a spec that the cfg puts in place of others.
struct Replacements<'a> {
    spec: &'a Spec,
    defs: &'a Definitions,
    targets: BTreeSet<Arc<str>>,
}

impl<'a> Replacements<'a> {
    fn of(spec: &'a Spec, defs: &'a Definitions) -> Self {
        let targets = (spec.operator_overrides.values().flatten())
            .map(|replacement| replacement.target.clone())
            .collect();
        Self {
            spec,
            defs,
            targets,
        }
    }

    /// Those of `names` that can change and are no actions, and in place of each action the
    /// replacements that it uses: an action has no value in a state, and what it uses may have one.
    /// Those that are `compared` already are left out.
    fn that_change(
        &self,
        names: impl IntoIterator<Item = Arc<str>>,
        compared: &BTreeSet<Arc<str>>,
    ) -> Vec<ChangingConstant> {
        let mut pending: Vec<Arc<str>> = names.into_iter().collect();
        let mut seen = compared.clone();
        let mut changing = Vec::new();
        while let Some(name) = pending.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let value = Expr::Var(name.clone());
            let Some(reads) = state_reads(&value, &self.spec.vars, self.defs) else {
                continue;
            };
            if reads.next_state && self.is_action(&name) {
                pending.extend(self.used_by(&name));
            } else {
                changing.push((name, value, reads));
            }
        }
        changing
            .into_iter()
            .map(|(name, value, reads)| ChangingConstant {
                given: self.params_of(&name).is_empty().then_some(value),
                otherwise: match reads.next_state {
                    true => Some(self.that_change(self.used_by(&name), &seen)),
                    false => None,
                },
                is_replacement: true,
                name,
                reads,
            })
            .collect()
    }

    fn params_of(&self, name: &Arc<str>) -> &[Arc<str>] {
        self.defs.get(name).map_or(&[], |(params, _)| params)
    }

    /// The replacements that `name` uses, but not those that only one of them uses.
    fn used_by(&self, name: &Arc<str>) -> BTreeSet<Arc<str>> {
        self.defs.get(name).map_or_else(BTreeSet::new, |(_, body)| {
            first_used(&self.targets, body, self.defs)
        })
    }

    /// Whether the definition `name`, which reaches a prime, is an action, or another expression
    /// whose value takes two states. The level of an operator of an instance is not known: one with
    /// parameters that calls one counts as an action, and any other is evaluated to tell.
    fn is_action(&self, name: &Arc<str>) -> bool {
        let params = self.params_of(name).len();
        let used = match params {
            0 => Expr::Var(name.clone()),
            _ => Expr::FnCall(name.clone(), vec![Expr::Lit(Value::Bool(true)); params]),
        };
        let level = LevelAnalysis::new(&self.spec.vars, self.defs).levels(&used);
        level.exact >= Level::Action || params > 0 && calls_instance(&used, self.defs, &[])
    }
}

impl RefinementSpec {
    /// Resolve `alias` against the spec's `INSTANCE` declarations and the already
    /// resolved instance definitions. Fails with a user-facing message when the
    /// alias is unknown, parameterized, unresolved, or the abstract module has no
    /// `Init`/`Next`. `defs` are the definitions of the run.
    pub fn resolve(alias: &Arc<str>, spec: &Spec, defs: &Definitions) -> Result<Self, String> {
        let instance = spec
            .instances
            .iter()
            .find(|i| i.alias.as_deref() == Some(alias.as_ref()))
            .ok_or_else(|| {
                format!("--check-refinement: no INSTANCE alias `{alias}` in the spec")
            })?;

        if !instance.params.is_empty() {
            return Err(format!(
                "--check-refinement: parameterized instance `{alias}` is not supported"
            ));
        }

        let names = resolved_instance_def_names(alias).ok_or_else(|| {
            format!(
                "--check-refinement: instance `{alias}` was not resolved; \
                 refinement needs a resolvable spec file path (not available in WASM)"
            )
        })?;

        let init_name = select_op(&names, "Init", is_init_name, alias)?;
        let next_name = select_op(&names, "Next", is_next_name, alias)?;

        let state = resolved_abstract_state(alias).ok_or_else(|| {
            format!("--check-refinement: the abstract module of `{alias}` was not resolved")
        })?;
        let given = |name: &Arc<str>| {
            let with = instance
                .substitutions
                .iter()
                .find(|(target, _)| target == name);
            with.map_or_else(|| Expr::Var(name.clone()), |(_, expr)| expr.clone())
        };
        let changing = |name: &Arc<str>, has_value: bool| {
            let expr = given(name);
            let reads = state_reads(&expr, &spec.vars, defs)?;
            Some(ChangingConstant {
                name: name.clone(),
                is_replacement: false,
                given: has_value.then_some(expr),
                reads,
                otherwise: None,
            })
        };
        let around = state.around.iter();
        let read_around: BTreeSet<Arc<str>> = around
            .map(|used| substitute_expr(used, &instance.substitutions))
            .filter_map(|used| state_reads(&used, &spec.vars, defs))
            .flat_map(|reads| reads.variables)
            .collect();
        let replacements = state.replacements.iter().cloned();
        let replacements = Replacements::of(spec, defs).that_change(replacements, &BTreeSet::new());
        let constants = state.constants.iter().map(|name| (name, true));
        let operators = state.operators.iter().map(|name| (name, false));
        let constants = constants
            .chain(operators)
            .filter_map(|(name, has_value)| changing(name, has_value))
            .chain(replacements)
            .collect();

        Ok(Self {
            alias: alias.clone(),
            init_name,
            next_name,
            mapping: state
                .variables
                .iter()
                .map(given)
                .chain(read_around.into_iter().map(Expr::Var))
                .collect(),
            constants,
        })
    }

    pub fn alias(&self) -> Arc<str> {
        self.alias.clone()
    }

    fn qualified(&self, op: &Arc<str>) -> Expr {
        Expr::QualifiedCall(
            Box::new(Expr::Var(self.alias.clone())),
            op.clone(),
            Vec::new(),
        )
    }

    fn state_env(&self, base: &Env, vars: &[Arc<str>], state: &State) -> Env {
        let mut env = base.clone();
        for (i, var) in vars.iter().enumerate() {
            if let Some(value) = state.values.get(i) {
                env.insert(var.clone(), value.clone());
            }
        }
        env
    }

    /// Whether the abstract image of an initial concrete state satisfies the
    /// abstract `Init`.
    pub fn init_holds(
        &self,
        state: &State,
        vars: &[Arc<str>],
        base: &Env,
        defs: &Definitions,
    ) -> Result<bool, EvalError> {
        let mut env = self.state_env(base, vars, state);
        match eval(&self.qualified(&self.init_name), &mut env, defs)? {
            Value::Bool(b) => Ok(b),
            other => Err(EvalError::type_mismatch_ctx(
                "Bool",
                other,
                "refinement Init",
            )),
        }
    }

    /// Whether a concrete transition refines the abstract spec: the abstract
    /// `Next` accepts the mapped transition, or the abstract image is unchanged
    /// (a stutter). `false` is a refinement violation.
    pub fn step_refines(
        &self,
        current: &State,
        successor: &State,
        vars: &[Arc<str>],
        base: &Env,
        defs: &Definitions,
    ) -> Result<bool, EvalError> {
        let mut env = self.state_env(base, vars, current);
        for (i, var) in vars.iter().enumerate() {
            if let Some(value) = successor.values.get(i) {
                env.insert(primed_name(var), value.clone());
            }
        }
        match eval(&self.qualified(&self.next_name), &mut env, defs)? {
            Value::Bool(true) => return Ok(true),
            Value::Bool(false) => {}
            other => {
                return Err(EvalError::type_mismatch_ctx(
                    "Bool",
                    other,
                    "refinement Next",
                ));
            }
        }

        // Stutter: is the abstract image unchanged? `env` already holds the
        // unprimed concrete state (the current state), so the mapping evaluated
        // there is the current abstract image; a fresh env holds the successor.
        let mut successor_env = self.state_env(base, vars, successor);
        let mut undecided = None;
        for mapping in &self.mapping {
            let before = eval(mapping, &mut env, defs)?;
            let after = after_step_from(&env, || eval(mapping, &mut successor_env, defs))?;
            match crate::eval::values_equal(&before, &after) {
                Ok(true) => {}
                Ok(false) => return Ok(false),
                Err(error) => undecided = undecided.or(Some(error)),
            }
        }
        let has_changed = |var: &Arc<str>| {
            let place = vars.iter().position(|name| name == var);
            place.is_some_and(|at| current.values.get(at) != successor.values.get(at))
        };
        let may_change = |constant: &ChangingConstant| {
            let reads = &constant.reads;
            reads.search_data || reads.variables.iter().any(has_changed)
        };
        let mut current_env = None;
        let mut pending: Vec<&ChangingConstant> = self.constants.iter().rev().collect();
        while let Some(constant) = pending.pop() {
            if !may_change(constant) {
                continue;
            }
            let compared = constant.given.as_ref().map(|given| {
                let current_env =
                    current_env.get_or_insert_with(|| self.state_env(base, vars, current));
                let before = eval(given, current_env, defs)?;
                let after = after_step_from(&env, || eval(given, &mut successor_env, defs))?;
                crate::eval::values_equal(&before, &after)
            });
            let error = match (compared, &constant.otherwise) {
                (Some(Ok(true)), _) => continue,
                (Some(Ok(false)), _) => return Ok(false),
                (Some(Err(error)), _) if !constant.reads.next_state => error,
                (Some(Err(_)), Some(otherwise)) => {
                    pending.extend(otherwise);
                    continue;
                }
                (Some(Err(_)) | None, _) => self.cannot_tell(constant),
            };
            undecided = undecided.or(Some(error));
        }
        undecided.map_or(Ok(true), Err)
    }

    fn cannot_tell(&self, constant: &ChangingConstant) -> EvalError {
        let name = crate::ast::written_name(&constant.name);
        let changed = match constant.is_replacement {
            true => format!(
                "`{name}`, which the cfg puts in place of a definition that the abstract module \
                 uses, and which has parameters and reads the state"
            ),
            false => format!(
                "the constant `{name}` of the abstract module, for which the instance has an \
                 operator or a primed expression that reads the state"
            ),
        };
        EvalError::domain_error(format!(
            "--check-refinement: cannot tell whether a step that is not one of `{}!{}` changes \
             {changed}",
            self.alias, self.next_name
        ))
    }
}
