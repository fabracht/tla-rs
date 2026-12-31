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

use crate::ast::{Env, Expr, Spec, State, Value};
use crate::eval::{
    Definitions, EvalError, StateReads, after_step_from, eval, free_names, resolved_abstract_state,
    resolved_instance_def_names, state_reads,
};
use crate::intern::primed_name;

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
    let is_exact = |canonical: &str| name == canonical || !definitions.contains_key(canonical);
    is_init_name(name) && is_exact("Init") || is_next_name(name) && is_exact("Next")
}

/// The names that an abstract module has a state in: what the instance gives them can change in a
/// step. A constant of the module is one because the instance can give it a changing expression.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AbstractState {
    pub variables: Vec<Arc<str>>,
    pub constants: Vec<Arc<str>>,
    /// The constants with parameters.
    pub operators: Vec<Arc<str>>,
}

/// The state of an abstract `module` with these `definitions`: the names it declares, and of those
/// that a module around it declares the ones that its `Init` or `Next` uses. All of them if these
/// use a name that is not known here.
pub(crate) fn abstract_state(module: &Spec, definitions: &Definitions) -> AbstractState {
    let is_known = |name: &Arc<str>| {
        definitions.contains_key(name)
            || module.vars.contains(name)
            || module.constants.contains(name)
    };
    let around = module.nested.as_ref().and_then(|scope| {
        let used = names_used(definitions, |name| may_select(definitions, name));
        used.iter().all(is_known).then_some((&scope.captured, used))
    });
    let is_observed = |name: &Arc<str>| {
        let around = around.as_ref();
        around.is_none_or(|(captured, used)| !captured.contains(name) || used.contains(name))
    };
    let observed = |declared: &[Arc<str>]| -> Vec<Arc<str>> {
        let names = declared.iter().filter(|name| is_observed(name));
        names.cloned().collect()
    };
    let (operators, constants) = observed(&module.constants)
        .into_iter()
        .partition(|name| module.constant_operators.contains_key(name));
    AbstractState {
        variables: observed(&module.vars),
        constants,
        operators,
    }
}

/// The names that the definitions for which `is_start` holds use, directly or through other
/// `definitions`.
fn names_used(definitions: &Definitions, is_start: impl Fn(&str) -> bool) -> BTreeSet<Arc<str>> {
    let starts = definitions.keys().filter(|name| is_start(name));
    let mut pending: Vec<Arc<str>> = starts.cloned().collect();
    let mut used = BTreeSet::new();
    while let Some(name) = pending.pop() {
        if used.insert(name.clone())
            && let Some((params, body)) = definitions.get(&name)
        {
            pending.extend(free_names(body, params));
        }
    }
    used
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
/// It covers the constants for which the instance has an expression that can change as well.
/// `without_value` are those of them that have no value to compare: an operator, or an
/// expression with a prime.
pub struct RefinementSpec {
    alias: Arc<str>,
    init_name: Arc<str>,
    next_name: Arc<str>,
    mapping: Vec<Expr>,
    without_value: Vec<(Arc<str>, StateReads)>,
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
            format!("--check-refinement: the abstract module of `{alias}` has no variables")
        })?;
        let given = |name: &Arc<str>| {
            let with = instance
                .substitutions
                .iter()
                .find(|(target, _)| target == name);
            with.map_or_else(|| Expr::Var(name.clone()), |(_, expr)| expr.clone())
        };
        let changing = |name: &Arc<str>| {
            let expr = given(name);
            let reads = state_reads(&expr, &spec.vars, defs)?;
            Some((name.clone(), expr, reads))
        };
        let (primed, constants): (Vec<_>, Vec<_>) = state
            .constants
            .iter()
            .filter_map(changing)
            .partition(|(_, _, reads)| reads.next_state);
        let operators = state.operators.iter().filter_map(changing);

        Ok(Self {
            alias: alias.clone(),
            init_name,
            next_name,
            mapping: state
                .variables
                .iter()
                .map(given)
                .chain(constants.into_iter().map(|(_, expr, _)| expr))
                .collect(),
            without_value: primed
                .into_iter()
                .chain(operators)
                .map(|(name, _, reads)| (name, reads))
                .collect(),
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
        let unknown = self
            .without_value
            .iter()
            .find(|(_, reads)| reads.search_data || reads.variables.iter().any(has_changed))
            .map(|(name, _)| {
                EvalError::domain_error(format!(
                    "--check-refinement: cannot tell whether a step that is not one of `{}!{}` \
                     changes the constant `{name}` of the abstract module, for which the instance \
                     has an operator or a primed expression that reads the state",
                    self.alias, self.next_name
                ))
            });
        undecided.or(unknown).map_or(Ok(true), Err)
    }
}
