use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
#[cfg(not(target_arch = "wasm32"))]
use std::fs::File;
#[cfg(not(target_arch = "wasm32"))]
use std::io::BufWriter;
use std::path::PathBuf;
use std::rc::Rc;
use std::sync::Arc;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

use indexmap::IndexSet;

#[cfg(not(target_arch = "wasm32"))]
use crate::ast::InstanceDecl;
use crate::ast::{
    AsFunction, Env, Expr, IntDomain, SafetyProperty, Spec, State, Transition, Value,
};
use crate::conditions::{Condition, Conditions};
use crate::eval::{
    CheckerStats as EvalCheckerStats, Definitions, EvalContext, EvalError, Generated,
    InitialStates, Observed, Observer, Origin, ReadRegisters, RunTime, Successors, bind_state,
    contains_prime_ref, eval, eval_with_context, evaluation_is_observable, expr_contains,
    expr_references, loads_tlcext, make_primed_names, observed_initial_states,
    observed_next_states, reads_variables, set_checker_level, set_initial_states, track_trace,
    update_checker_stats,
};
#[cfg(not(target_arch = "wasm32"))]
use crate::eval::{set_parameterized_instances, set_resolved_instances};
use crate::export::{DotExport, DotMode, EdgeList, export_dot};
use crate::found_states::{FoundStates, MAX_VIEW_RENAMINGS, StateView};
use crate::graph::StateGraph;
use crate::invariants::{Invariants, Verdict};
use crate::liveness::{self, LivenessViolation};
#[cfg(not(target_arch = "wasm32"))]
use crate::modules::{
    InstanceResolution, ModuleError, ModuleRegistry, declared_instances, resolve_instance_list,
    varying_let_instances,
};
use crate::register_history::{RegisterHistory, RenamedStates, StateRegisters};
use crate::shared_values::{HashesValues, forget_hashes};
use crate::state_budget::{HeldStates, Produced, ReachedLimit, StateLimits};
use crate::stdlib;
use crate::symmetry::{Permutation, SymmetryConfig};

/// The least time between two lines on the progress of a search after its first states.
const SECONDS_BETWEEN_REPORTS: f64 = 1.0;

const SYMMETRY_EXPANSION_STATES: usize = 1_000_000;

/// How many states liveness explores without the cfg `VIEW` at least, when no
/// `--max-states` is given.
const VIEW_EXPANSION_STATES: usize = 10_000;

/// The [`HeldStates::bytes`] that this search may reach whatever the first one held.
const VIEW_EXPANSION_BYTES: usize = 150_000_000;

#[derive(Clone, Debug)]
pub struct CheckerConfig {
    pub max_states: Option<usize>,
    pub max_depth: Option<usize>,
    pub max_seconds: Option<u64>,
    pub symmetric_constants: Vec<Arc<str>>,
    /// The cfg `SYMMETRY` definition, by name: a set of permutations of model
    /// values, with the number of arguments of the operator its body applies as
    /// written (`None` for a `LET`), which TLC compares with its permutations.
    pub symmetry_definition: Option<(Arc<str>, Expr, Option<usize>)>,
    #[cfg(not(target_arch = "wasm32"))]
    pub export_dot_path: Option<PathBuf>,
    pub allow_deadlock: bool,
    pub check_liveness: bool,
    pub quiet: bool,
    pub quick_mode: bool,
    pub verbosity: u8,
    pub json_output: bool,
    pub continue_on_violation: bool,
    pub count_properties: Vec<Arc<str>>,
    pub export_dot_string: bool,
    pub dot_mode: DotMode,
    pub spec_path: Option<PathBuf>,
    #[cfg(not(target_arch = "wasm32"))]
    pub trace_json_path: Option<PathBuf>,
    pub state_constraints: Vec<Expr>,
    /// The cfg names of `state_constraints`, in order; one given otherwise (the
    /// MCP `state_constraint`) has none.
    pub state_constraint_names: Vec<Option<Arc<str>>>,
    /// The cfg `ACTION_CONSTRAINT`s: a transition that falsifies one is not taken.
    pub action_constraints: Vec<Expr>,
    /// The cfg names of `action_constraints`, in order.
    pub action_constraint_names: Vec<Option<Arc<str>>>,
    /// Whether a cfg `INVARIANT` list chose the invariants, rather than the
    /// naming convention.
    pub cfg_invariants: bool,
    /// The cfg `VIEW`: states with the same value of it are the same state.
    pub view: Option<Expr>,
    /// The name the cfg gives the `VIEW`, for messages.
    pub view_name: Option<Arc<str>>,
    /// The cfg `POSTCONDITION`s, in order: evaluated once the search ends.
    pub postconditions: Vec<Postcondition>,
    pub allow_unassigned_stutter: bool,
    pub use_inference_engine: bool,
    /// Maximum enumerable sizes for the eager set-enumeration operators
    /// (`SUBSET`, `Permutations`, `SubBag`); raising them trades safety against
    /// state/space blowup.
    pub max_powerset: usize,
    pub max_permutations: usize,
    pub max_subbag_copies: usize,
    /// Verify that the concrete spec refines the abstract spec reached through the
    /// named non-parameterized `INSTANCE` alias — `Spec => Alias!Spec`. Each
    /// concrete transition must satisfy the abstract `Next` or leave the abstract
    /// state unchanged (a stutter), and every initial state must satisfy the
    /// abstract `Init`.
    pub check_refinement: Option<Arc<str>>,
    /// Names of the cfg `PROPERTY` definitions, reported as checked on success.
    pub properties: Vec<Arc<str>>,
    /// Which liveness checker runs: the property-shape checks, or the tableau of
    /// the negated property (any temporal formula, with TLC's classification).
    pub liveness_engine: LivenessEngine,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum LivenessEngine {
    Legacy,
    #[default]
    Tableau,
}

impl LivenessEngine {
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "legacy" => Some(Self::Legacy),
            "tableau" => Some(Self::Tableau),
            _ => None,
        }
    }
}

impl Default for CheckerConfig {
    fn default() -> Self {
        Self {
            max_states: Some(1_000_000),
            max_depth: Some(100),
            max_seconds: None,
            symmetric_constants: Vec::new(),
            symmetry_definition: None,
            #[cfg(not(target_arch = "wasm32"))]
            export_dot_path: None,
            allow_deadlock: false,
            check_liveness: false,
            quiet: false,
            quick_mode: false,
            verbosity: 1,
            json_output: false,
            continue_on_violation: false,
            count_properties: Vec::new(),
            export_dot_string: false,
            dot_mode: DotMode::default(),
            spec_path: None,
            #[cfg(not(target_arch = "wasm32"))]
            trace_json_path: None,
            state_constraints: Vec::new(),
            state_constraint_names: Vec::new(),
            action_constraints: Vec::new(),
            action_constraint_names: Vec::new(),
            cfg_invariants: false,
            view: None,
            view_name: None,
            postconditions: Vec::new(),
            allow_unassigned_stutter: false,
            use_inference_engine: false,
            max_powerset: 20,
            max_permutations: 10,
            max_subbag_copies: 20,
            check_refinement: None,
            properties: Vec::new(),
            liveness_engine: LivenessEngine::default(),
        }
    }
}

impl CheckerConfig {
    pub fn new() -> Self {
        Self::default()
    }
}

/// A cfg `POSTCONDITION`: a condition on the search as a whole, such as
/// `TLCGet("distinct") = 4`, that reads no state.
#[derive(Debug, Clone)]
pub struct Postcondition {
    pub name: Arc<str>,
    pub expr: Expr,
}

/// The first cfg `POSTCONDITION` that does not hold: it is FALSE, or evaluating it
/// fails with `error`.
#[derive(Debug)]
pub struct PostconditionFailure {
    pub name: Arc<str>,
    pub error: Option<EvalError>,
}

impl PostconditionFailure {
    pub fn describe(&self) -> String {
        match &self.error {
            None => format!("Postcondition {} is false", self.name),
            Some(error) => format!(
                "Evaluating postcondition {} failed: {}",
                self.name,
                format_eval_error(error)
            ),
        }
    }
}

#[derive(Debug)]
pub struct Counterexample {
    pub trace: Vec<State>,
    pub actions: Vec<Option<Arc<str>>>,
    pub violated_invariant: usize,
}

/// A concrete behavior that breaks the refinement `Spec => Alias!Spec`: either an
/// initial state whose abstract image fails the abstract `Init`, or a transition
/// whose abstract image is neither an abstract `Next` step nor a stutter.
#[derive(Debug)]
pub struct RefinementViolation {
    pub trace: Vec<State>,
    pub actions: Vec<Option<Arc<str>>>,
    pub alias: Arc<str>,
    pub at_init: bool,
}

/// Which safety part of a cfg `PROPERTY` failed: a state predicate on an initial
/// state, or a `[][A]_v` conjunct on a transition.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PropertyViolationKind {
    Init,
    Action,
}

/// A behavior that violates the safety part of a cfg `PROPERTY`. For `Init` the trace
/// is the offending initial state; for `Action` it ends with the offending transition.
#[derive(Debug)]
pub struct PropertyViolation {
    pub property: Arc<str>,
    pub kind: PropertyViolationKind,
    pub trace: Vec<State>,
    pub actions: Vec<Option<Arc<str>>>,
}

#[derive(Debug, Default)]
pub struct CheckStats {
    pub states_explored: usize,
    pub transitions: usize,
    pub transitions_by_action: BTreeMap<Option<Arc<str>>, usize>,
    pub max_depth_reached: usize,
    pub elapsed_secs: f64,
    pub violation_count: usize,
    pub violation_traces: Vec<Counterexample>,
    pub violations_by_invariant: Vec<(Option<Arc<str>>, usize)>,
    pub property_stats: Vec<PropertyStats>,
    pub dot_graph: Option<String>,
    pub properties_checked: Vec<Arc<str>>,
    /// Under `--continue`: violations of `PROPERTY` action parts, counted by
    /// property, with up to ten of their traces. An initial-state violation always
    /// stops the check, as in TLC.
    pub violations_by_property: Vec<(Arc<str>, usize)>,
    pub property_violation_traces: Vec<PropertyViolation>,
    pub states_generated: usize,
    pub distinct_states: usize,
    pub states_left_on_queue: usize,
    /// The `POSTCONDITION` that does not hold after a search that found a violation;
    /// when nothing else fails it is [`CheckResult::PostconditionFailure`].
    pub postcondition_failure: Option<PostconditionFailure>,
}

#[derive(Clone, Debug)]
pub struct PropertyStats {
    pub name: Arc<str>,
    pub satisfied: usize,
    pub violated: usize,
    pub errors: usize,
    /// Why the definition has no boolean value in the first state counted in `errors`.
    pub first_error: Option<String>,
    pub depth_satisfied: BTreeMap<usize, usize>,
    pub depth_total: BTreeMap<usize, usize>,
}

impl PropertyStats {
    /// The states in which the definition has no boolean value, and why in the first one.
    pub fn error_summary(&self) -> Option<String> {
        self.first_error.as_ref().map(|first| {
            let states = match self.errors {
                1 => "1 state".to_owned(),
                errors => format!("{errors} states"),
            };
            format!("no value in {states}: {first}")
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SuccessorCheck {
    Constraint,
    ActionConstraint,
    Refinement,
    View,
    ActionProperty,
}

impl SuccessorCheck {
    /// The cfg directive or mapping the check comes from, as an error note names it.
    pub fn description(self) -> &'static str {
        match self {
            SuccessorCheck::Constraint => "CONSTRAINT",
            SuccessorCheck::ActionConstraint => "ACTION_CONSTRAINT",
            SuccessorCheck::Refinement => "the refinement check (--check-refinement)",
            SuccessorCheck::View => "VIEW",
            SuccessorCheck::ActionProperty => "an action PROPERTY",
        }
    }

    pub fn json_status(self) -> &'static str {
        match self {
            SuccessorCheck::Constraint => "constraint_error",
            SuccessorCheck::ActionConstraint => "constraint_error",
            SuccessorCheck::Refinement => "refinement_error",
            SuccessorCheck::View => "view_error",
            SuccessorCheck::ActionProperty => "property_error",
        }
    }
}

#[derive(Debug)]
pub enum CheckResult {
    Ok(CheckStats),
    InvariantViolation(Counterexample, CheckStats),
    RefinementViolation(RefinementViolation, CheckStats),
    LivenessViolation(LivenessViolation, CheckStats),
    PropertyViolation(PropertyViolation, CheckStats),
    Deadlock(Vec<State>, Vec<Option<Arc<str>>>, CheckStats),
    PostconditionFailure(PostconditionFailure, CheckStats),
    /// The statistics of this and the next three hold the violations recorded before the
    /// error under [`CheckerConfig::continue_on_violation`].
    InitError(EvalError, CheckStats),
    NextError(
        EvalError,
        Vec<State>,
        Vec<Option<Arc<str>>>,
        Option<String>,
        CheckStats,
    ),
    /// An error evaluating a check on a successor `Next` produced; the trace ends
    /// at that successor.
    SuccessorError(
        SuccessorCheck,
        EvalError,
        Vec<State>,
        Vec<Option<Arc<str>>>,
        Option<String>,
        CheckStats,
    ),
    InvariantError(
        EvalError,
        Vec<State>,
        Vec<Option<Arc<str>>>,
        Option<String>,
        InvariantState,
        CheckStats,
    ),
    LivenessError(LivenessError, CheckStats),
    MaxStatesExceeded {
        limit: usize,
        stats: CheckStats,
    },
    MaxDepthExceeded {
        limit: usize,
        stats: CheckStats,
    },
    MaxTimeExceeded(CheckStats),
    NoInitialStates,
    PrepareError(PrepareSpecError),
}

/// The trace that the report of a run shows.
#[derive(Debug)]
pub enum ReportedTrace<'r> {
    /// The states of a behavior up to a violation, a deadlock or an error, and the action that
    /// led to each.
    Steps {
        states: &'r [State],
        actions: &'r [Option<Arc<str>>],
        violated_invariant: Option<usize>,
        violated_property: Option<&'r str>,
    },
    Lasso(&'r LivenessViolation),
}

impl<'r> ReportedTrace<'r> {
    fn steps(states: &'r [State], actions: &'r [Option<Arc<str>>]) -> Self {
        Self::Steps {
            states,
            actions,
            violated_invariant: None,
            violated_property: None,
        }
    }

    fn of_property(violation: &'r PropertyViolation) -> Self {
        Self::Steps {
            states: &violation.trace,
            actions: &violation.actions,
            violated_invariant: None,
            violated_property: Some(&violation.property),
        }
    }

    fn of_invariant(counterexample: &'r Counterexample) -> Self {
        Self::Steps {
            states: &counterexample.trace,
            actions: &counterexample.actions,
            violated_invariant: Some(counterexample.violated_invariant),
            violated_property: None,
        }
    }

    /// The first trace recorded under [`CheckerConfig::continue_on_violation`], as the report
    /// shows them: that of a property before that of an invariant.
    fn first_recorded(stats: &'r CheckStats) -> Option<Self> {
        let property = stats.property_violation_traces.first();
        property
            .map(Self::of_property)
            .or_else(|| stats.violation_traces.first().map(Self::of_invariant))
    }
}

impl CheckResult {
    /// The trace that ends the run, or the first one recorded when it ends without any.
    pub fn reported_trace(&self) -> Option<ReportedTrace<'_>> {
        match self {
            CheckResult::InvariantViolation(counterexample, _) => {
                Some(ReportedTrace::of_invariant(counterexample))
            }
            CheckResult::RefinementViolation(violation, _) => {
                Some(ReportedTrace::steps(&violation.trace, &violation.actions))
            }
            CheckResult::PropertyViolation(violation, _) => {
                Some(ReportedTrace::of_property(violation))
            }
            CheckResult::LivenessViolation(violation, _) => Some(ReportedTrace::Lasso(violation)),
            CheckResult::Deadlock(trace, actions, _)
            | CheckResult::NextError(_, trace, actions, ..)
            | CheckResult::SuccessorError(_, _, trace, actions, ..)
            | CheckResult::InvariantError(_, trace, actions, ..) => {
                Some(ReportedTrace::steps(trace, actions))
            }
            CheckResult::Ok(stats)
            | CheckResult::PostconditionFailure(_, stats)
            | CheckResult::InitError(_, stats)
            | CheckResult::LivenessError(_, stats)
            | CheckResult::MaxStatesExceeded { stats, .. }
            | CheckResult::MaxDepthExceeded { stats, .. }
            | CheckResult::MaxTimeExceeded(stats) => ReportedTrace::first_recorded(stats),
            CheckResult::NoInitialStates | CheckResult::PrepareError(_) => None,
        }
    }

    /// The statistics of a search that recorded violations, under
    /// [`CheckerConfig::continue_on_violation`], before the evaluation error it ended at.
    pub fn violations_before_error(&self) -> Option<&CheckStats> {
        self.stats_before_error()
            .filter(|stats| stats.violation_count > 0)
    }

    /// The statistics of a search that ended at an evaluation error, if it recorded violations or
    /// counted definitions ([`CheckerConfig::count_properties`]) until then.
    pub fn stats_before_error(&self) -> Option<&CheckStats> {
        match self {
            CheckResult::InitError(_, stats)
            | CheckResult::NextError(.., stats)
            | CheckResult::SuccessorError(.., stats)
            | CheckResult::InvariantError(.., stats) => {
                (stats.violation_count > 0 || !stats.property_stats.is_empty()).then_some(stats)
            }
            _ => None,
        }
    }
}

/// The state whose invariants failed to evaluate: an initial state, a successor
/// within the `CONSTRAINT` and `ACTION_CONSTRAINT`, or one outside them, which is
/// checked but not explored.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvariantState {
    Initial,
    Explored,
    Excluded,
}

/// An error evaluating the spec while checking liveness, after the state search:
/// in the property `property`, or in the fairness constraints when it is `None`.
#[derive(Debug)]
pub struct LivenessError {
    pub property: Option<Arc<str>>,
    pub error: EvalError,
}

impl LivenessError {
    fn fairness(error: EvalError) -> Self {
        Self {
            property: None,
            error,
        }
    }

    fn property(name: &Arc<str>) -> impl FnOnce(EvalError) -> Self + '_ {
        move |error| Self {
            property: Some(name.clone()),
            error,
        }
    }
}

#[derive(Debug)]
pub enum PrepareSpecError {
    InstanceError(EvalError),
    /// A module the spec extends or instantiates does not parse, or the spec uses
    /// an operator of a standard module it does not import.
    ModuleParse(String),
    MissingConstants(Vec<Arc<str>>),
    AssumeViolation(usize),
    AssumeError(usize, EvalError),
    NonModelValueSymmetry(Arc<str>, Vec<String>),
    /// A cfg `SYMMETRY` definition TLC rejects: a part that is not a constant set
    /// of permutations, or no permutation at all.
    InvalidSymmetry(Arc<str>, String),
    RefinementConfigError(String),
    /// A liveness property the tableau checker cannot translate.
    LivenessProperty(String),
    /// A cfg `Name <- Definition` whose definition is missing, takes a different
    /// number of arguments than `Name`, or does not evaluate to a constant value.
    ConstantSubstitution(String),
    /// The spec defines no initial predicate and the cfg names none.
    MissingInit,
    /// A condition that TLC evaluates once, as a constant, is not TRUE: a conjunct of
    /// the `SPECIFICATION`, or, in a module without variables, an invariant, say. Or the
    /// `VIEW` is a constant.
    FalseConstant(String),
    /// The cfg `POSTCONDITION` of this name is a constant expression.
    ConstantPostcondition(Arc<str>),
}

pub const MISSING_INIT_MESSAGE: &str = "missing Init definition";

impl PrepareSpecError {
    /// The error as one line, an ASSUME named by where `spec` writes it.
    pub fn describe(&self, spec: &Spec) -> String {
        match self {
            PrepareSpecError::InstanceError(error) => {
                format!("error evaluating an instance: {}", format_eval_error(error))
            }
            PrepareSpecError::MissingConstants(names) => {
                let names: Vec<&str> = names.iter().map(|name| name.as_ref()).collect();
                format!("missing constant values: {}", names.join(", "))
            }
            PrepareSpecError::AssumeViolation(index) => {
                format!("{} evaluated to FALSE", spec.describe_assume(*index))
            }
            PrepareSpecError::AssumeError(index, error) => format!(
                "{}: {}",
                spec.describe_assume(*index),
                format_eval_error(error)
            ),
            PrepareSpecError::NonModelValueSymmetry(name, members) => format!(
                "symmetry set '{name}' contains values that are not model values: {}",
                members.join(", ")
            ),
            PrepareSpecError::InvalidSymmetry(name, reason) => {
                format!("SYMMETRY '{name}': {reason}")
            }
            PrepareSpecError::ModuleParse(message)
            | PrepareSpecError::RefinementConfigError(message)
            | PrepareSpecError::LivenessProperty(message)
            | PrepareSpecError::ConstantSubstitution(message)
            | PrepareSpecError::FalseConstant(message) => message.clone(),
            PrepareSpecError::ConstantPostcondition(name) => {
                format!("the postcondition {name} cannot be a constant")
            }
            PrepareSpecError::MissingInit => MISSING_INIT_MESSAGE.to_string(),
        }
    }
}

/// A condition of a module without variables that TLC evaluates once, as the
/// constant it is, while it reads the cfg: what TLC calls it, and its name
/// when it has one (an MCP `state_constraint` has none).
struct ConstantCondition<'a> {
    kind: &'static str,
    name: Option<Arc<str>>,
    expr: &'a Expr,
}

impl ConstantCondition<'_> {
    /// The error TLC reports for the condition equal to `value`.
    fn equal_to(&self, value: &Value) -> PrepareSpecError {
        let (kind, value) = (self.kind, constant_text(value));
        PrepareSpecError::FalseConstant(match &self.name {
            Some(name) => format!("the {kind} {name} is equal to {value}"),
            None => format!("the {kind} is equal to {value}"),
        })
    }
}

/// The name of the condition at `index` of `names`.
fn condition_name(names: &[Option<Arc<str>>], index: usize) -> Option<Arc<str>> {
    names.get(index).cloned().flatten()
}

/// `value` as TLC prints it in the error for a constant condition.
fn constant_text(value: &Value) -> String {
    match value {
        Value::Bool(true) => "TRUE".to_string(),
        Value::Bool(false) => "FALSE".to_string(),
        other => format_value(other),
    }
}

/// The conjuncts of `init`, an initial predicate whose written conjuncts are
/// not known, each with its name when it is a constant (`Expr::Var`) or `TRUE`
/// or `FALSE`.
pub(crate) fn init_conjuncts(init: &Expr) -> Vec<(Option<Arc<str>>, &Expr)> {
    match init {
        Expr::Lit(value @ Value::Bool(_)) => vec![(Some(Arc::from(constant_text(value))), init)],
        Expr::Var(name) => vec![(Some(name.clone()), init)],
        Expr::And(left, right) => init_conjuncts(left)
            .into_iter()
            .chain(init_conjuncts(right))
            .collect(),
        other => vec![(None, other)],
    }
}

/// The initial predicate of `spec` once TLC has read its `SPECIFICATION`: a conjunct
/// that reads no variable and is written as a name (of a definition or a constant) or as
/// `TRUE` or `FALSE` (`Spec::specification_init`) is evaluated as a constant and dropped
/// when TRUE (FALSE makes the spec trivially false, another value is not a spec). A
/// conjunct that fails to evaluate, one that reads what the search leaves behind
/// (`TLCGet`) and every other one is kept for the search. `None` when no conjunct is
/// kept: the run then has no initial state.
fn init_without_constants(
    spec: &Spec,
    domains: &Env,
    defs: &Definitions,
) -> Result<Option<Expr>, PrepareSpecError> {
    let mut kept: Vec<Expr> = Vec::new();
    let conjuncts: Vec<(Option<Arc<str>>, &Expr)> = match &spec.specification_init {
        Some(written) => written
            .iter()
            .map(|(name, conjunct)| (name.clone(), conjunct))
            .collect(),
        None => spec.init.iter().flat_map(init_conjuncts).collect(),
    };
    for (name, conjunct) in conjuncts {
        let value = name
            .filter(|_| is_seen_as_constant(conjunct, spec, defs))
            .and_then(|name| Some((name, value_in_run(conjunct, domains, defs)?)));
        let Some((name, value)) = value else {
            kept.push(conjunct.clone());
            continue;
        };
        match value {
            Value::Bool(true) => {}
            Value::Bool(false) => {
                return Err(PrepareSpecError::FalseConstant(format!(
                    "the spec is trivially false because {name} is false"
                )));
            }
            other => {
                return Err(PrepareSpecError::FalseConstant(format!(
                    "the operator {name}, which equals {}, cannot be used as a spec",
                    constant_text(&other)
                )));
            }
        }
    }
    Ok(kept
        .into_iter()
        .reduce(|left, right| Expr::And(Box::new(left), Box::new(right))))
}

/// Whether no variable, `TLCGet` or `TLCSet` is seen in `expr`. An instance with parameters
/// can hide one, which its evaluation then shows ([`value_in_run`]).
fn is_seen_as_constant(expr: &Expr, spec: &Spec, defs: &Definitions) -> bool {
    !crate::eval::is_seen_to_read_variables(expr, &spec.vars, defs)
        && !crate::eval::uses_search_data(expr, defs)
}

/// The value `expr` has in every state, evaluated where the variables have none: `None` when
/// that fails or reads what changes during the search.
fn value_in_run(expr: &Expr, constants: &Env, defs: &Definitions) -> Option<Value> {
    let evaluate = || eval(expr, &mut constants.clone(), defs);
    match crate::eval::noting_search_reads(evaluate) {
        (Ok(value), false) => Some(value),
        _ => None,
    }
}

/// `domains` without the constants the cfg replaces by a definition that has no
/// [`value_in_run`], or that uses one of these.
fn constants_of_run(spec: &Spec, domains: &Env, defs: &Definitions) -> Env {
    let mut constants = domains.clone();
    loop {
        let varying: Vec<&Arc<str>> = spec
            .constant_substitutions
            .iter()
            .filter(|(name, target)| {
                constants.contains_key(name)
                    && value_in_run(&Expr::Var(target.clone()), &constants, defs).is_none()
            })
            .map(|(name, _)| name)
            .collect();
        if varying.is_empty() {
            return constants;
        }
        for name in varying {
            constants.remove(name);
        }
    }
}

/// The conditions of `config`'s `CONSTRAINT`s, followed by those of its
/// `ACTION_CONSTRAINT`s.
fn constraints_of(config: &CheckerConfig) -> impl Iterator<Item = ConstantCondition<'_>> {
    let states = config.state_constraints.iter().enumerate();
    let steps = config.action_constraints.iter().enumerate();
    states
        .map(|(index, expr)| ConstantCondition {
            kind: "constraint",
            name: condition_name(&config.state_constraint_names, index),
            expr,
        })
        .chain(steps.map(|(index, expr)| ConstantCondition {
            kind: "action constraint",
            name: condition_name(&config.action_constraint_names, index),
            expr,
        }))
}

/// The error TLC reports for a `CONSTRAINT` or `ACTION_CONSTRAINT` that is a constant
/// equal to FALSE, which leaves nothing to check. One that is no Boolean, has no
/// [`value_in_run`], or prints or takes a random element is kept for the search.
fn refuse_false_constraint(
    constraint: &ConstantCondition<'_>,
    spec: &Spec,
    domains: &Env,
    defs: &Definitions,
) -> Result<(), PrepareSpecError> {
    if !is_seen_as_constant(constraint.expr, spec, defs) {
        return Ok(());
    }
    let is_false = |constants: &Env| {
        let (value, seen) =
            crate::eval::without_effects(|| value_in_run(constraint.expr, constants, defs));
        value == Some(Value::Bool(false)) && !seen.effect_run
    };
    if !is_false(domains) {
        return Ok(());
    }
    let (constants, _) = crate::eval::without_effects(|| constants_of_run(spec, domains, defs));
    match is_false(&constants) {
        true => Err(constraint.equal_to(&Value::Bool(false))),
        false => Ok(()),
    }
}

/// The error TLC reports for a `VIEW` that is a constant: all states would have one view
/// value, and the search would end after the first of them. TLC does not take a number, a
/// string or a `TLCSet` as the whole `VIEW` for a constant.
fn refuse_constant_view(
    spec: &Spec,
    config: &CheckerConfig,
    domains: &Env,
    defs: &Definitions,
) -> Result<(), PrepareSpecError> {
    let is_refused = |view: &&Expr| {
        !matches!(
            view,
            Expr::Lit(Value::Int(_) | Value::Str(_)) | Expr::TLCSet(..)
        ) && !crate::eval::is_seen_to_read_variables(view, &spec.vars, defs)
            && !crate::eval::reads_search_data(view, defs)
    };
    let Some(view) = config.view.as_ref().filter(is_refused) else {
        return Ok(());
    };
    let (value, _) = crate::eval::without_effects(|| {
        value_in_run(view, &constants_of_run(spec, domains, defs), defs)
    });
    if value.is_none() {
        return Ok(());
    }
    let name = config.view_name.as_deref().unwrap_or("VIEW");
    Err(PrepareSpecError::FalseConstant(format!(
        "the view function {name} cannot be a constant"
    )))
}

/// The constraints that [`refuse_false_constraint`] is asked about where the search first
/// finds them FALSE, because their evaluation could take long, or not end, and the search
/// may never need it.
struct UnjudgedConstraints<'a> {
    constraints: Vec<ConstantCondition<'a>>,
    waiting: Vec<Cell<bool>>,
    found_false: Cell<Option<usize>>,
}

impl<'a> UnjudgedConstraints<'a> {
    /// The constraints of `config` that are left once the others are judged.
    fn after_judging_others(
        spec: &Spec,
        config: &'a CheckerConfig,
        domains: &Env,
        defs: &Definitions,
    ) -> Result<Self, PrepareSpecError> {
        let constraints: Vec<_> = constraints_of(config).collect();
        let mut waiting = Vec::with_capacity(constraints.len());
        for constraint in &constraints {
            let waits = !crate::eval::is_simple(constraint.expr, domains, defs);
            if !waits {
                refuse_false_constraint(constraint, spec, domains, defs)?;
            }
            waiting.push(Cell::new(waits));
        }
        Ok(UnjudgedConstraints {
            constraints,
            waiting,
            found_false: Cell::new(None),
        })
    }

    /// Notes that the search found the constraint at `index` FALSE.
    fn note_false(&self, index: usize) {
        if self.waiting.get(index).is_some_and(Cell::take) {
            self.found_false.set(Some(index));
        }
    }

    /// Judges the constraint found FALSE since the last call.
    fn judge(
        &self,
        spec: &Spec,
        domains: &Env,
        defs: &Definitions,
    ) -> Result<(), PrepareSpecError> {
        match self
            .found_false
            .take()
            .and_then(|index| self.constraints.get(index))
        {
            Some(constraint) => refuse_false_constraint(constraint, spec, domains, defs),
            None => Ok(()),
        }
    }
}

/// Checks the conditions of `spec`, a module without variables, as TLC does
/// once its ASSUMEs hold, and returns the initial predicate left to search
/// ([`init_without_constants`]). TLC evaluates each condition that is a constant
/// while it reads the cfg: a FALSE one is an error naming it, as is an
/// invariant equal to another value. An invariant or the state-predicate part
/// of a `PROPERTY` that is not a constant (it uses `ENABLED`, say) or fails to
/// evaluate, or a property that is not a Boolean, is kept for the states of the
/// run, as is a temporal `PROPERTY` (its `[]P`, `[][A]_v` and liveness parts;
/// the invariant `P` of a `PROPERTY` `[]P` is told from an `INVARIANT` of the
/// same name by its body, which is not the definition's), so without an
/// initial predicate TLC reports that the cfg specifies none. A
/// `CONSTRAINT` or `ACTION_CONSTRAINT` that is not a constant Boolean is
/// ignored.
fn check_constant_module(
    spec: &Spec,
    config: &CheckerConfig,
    domains: &Env,
    defs: &Definitions,
) -> Result<Option<Expr>, PrepareSpecError> {
    let init = init_without_constants(spec, domains, defs)?;
    let evaluate = |expr: &Expr| {
        (!reads_variables(expr, &spec.vars, defs))
            .then(|| eval(expr, &mut domains.clone(), defs).ok())
            .flatten()
    };
    let mut needs_init = false;
    let invariants = spec
        .invariants
        .iter()
        .enumerate()
        .map(|(index, expr)| ConstantCondition {
            kind: "invariant",
            name: condition_name(&spec.invariant_names, index),
            expr,
        });
    for invariant in invariants {
        let from_property = invariant.name.as_ref().is_some_and(|name| {
            config.properties.contains(name)
                && spec
                    .definitions
                    .get(name)
                    .is_none_or(|(_, body)| body.as_ref() != invariant.expr)
        });
        if from_property {
            needs_init = true;
            continue;
        }
        match evaluate(invariant.expr) {
            Some(Value::Bool(true)) => {}
            Some(value) => return Err(invariant.equal_to(&value)),
            None => needs_init = true,
        }
    }
    let properties = spec
        .safety_properties
        .iter()
        .filter_map(|property| match property {
            SafetyProperty::Init { name, predicate } => Some(ConstantCondition {
                kind: "property",
                name: Some(name.clone()),
                expr: predicate,
            }),
            SafetyProperty::Action { .. } => None,
        });
    for property in properties {
        match evaluate(property.expr) {
            Some(Value::Bool(true)) => {}
            Some(value @ Value::Bool(false)) => return Err(property.equal_to(&value)),
            _ => needs_init = true,
        }
    }
    if spec
        .safety_properties
        .iter()
        .any(|property| matches!(property, SafetyProperty::Action { .. }))
        || spec
            .liveness_properties
            .iter()
            .any(|property| !property.from_specification)
    {
        needs_init = true;
    }
    for constraint in constraints_of(config) {
        refuse_false_constraint(&constraint, spec, domains, defs)?;
    }
    match (init, needs_init) {
        (None, true) => Err(PrepareSpecError::MissingInit),
        (init, _) => Ok(init),
    }
}

/// Why the spec cannot use a name that it uses, as SANY reports it: an operator of a standard
/// module that is not imported, by `EXTENDS` (directly or through the user modules it extends) or
/// by an unnamed `INSTANCE`, or a name that nothing declares, defines or imports. That holds for
/// each module that the spec reaches or that is nested in one, and without a `spec_path` for the
/// standard operators of the spec itself.
pub fn unknown_operator(
    spec: &Spec,
    #[cfg(not(target_arch = "wasm32"))] spec_path: Option<&std::path::Path>,
) -> Option<String> {
    #[cfg(not(target_arch = "wasm32"))]
    if let Some(path) = spec_path {
        return ModuleRegistry::for_spec(spec).unknown_operator(spec, path);
    }
    let unnamed = spec.instances.iter().filter(|inst| inst.alias.is_none());
    let imported: Vec<&Arc<str>> = unnamed
        .map(|inst| &inst.module_name)
        .chain(&spec.extends)
        .collect();
    let is_imported = |name: &str| {
        let gives = |module: &&Arc<str>| stdlib::definition_seen_through(module, name).is_some();
        imported.iter().any(gives)
    };
    let name = stdlib::unimported_operator(spec, is_imported)?;
    Some(stdlib::not_imported(name, stdlib::defining_module(name)?))
}

#[cfg(not(target_arch = "wasm32"))]
fn load_module_extends(
    name: &Arc<str>,
    spec_path: &std::path::Path,
    registry: &mut ModuleRegistry,
    extended_defs: &mut Definitions,
    ancestors: &mut Vec<Arc<str>>,
    merged: &Definitions,
) -> Result<bool, PrepareSpecError> {
    if ancestors.contains(name) {
        return Err(module_load_error(name, ModuleError::cycle(ancestors, name)));
    }

    if let Some(cached) = registry.get(name) {
        for (def_name, def) in &cached.definitions {
            extended_defs.insert(def_name.clone(), def.clone());
        }
        return Ok(true);
    }

    let (child_extends, child_defs, mut is_merged) = match registry.load(name, spec_path) {
        Ok(loaded) => (
            loaded.extends.clone(),
            loaded.definitions.clone(),
            loaded
                .definitions
                .keys()
                .all(|name| merged.contains_key(name) || loaded.defines_local(name)),
        ),
        Err(error) => return Err(module_load_error(name, error)),
    };

    ancestors.push(name.clone());
    for ext in &child_extends {
        if !registry.is_standard(ext, spec_path) {
            is_merged &=
                load_module_extends(ext, spec_path, registry, extended_defs, ancestors, merged)?;
        }
    }
    ancestors.pop();

    for (def_name, def) in child_defs {
        extended_defs.insert(def_name, def);
    }

    Ok(is_merged)
}

/// Loads module `name` with what it extends and instances merged in, once, and
/// the modules of its named instances in turn, so a module's nested instances
/// are known before the paths it reaches them by are resolved. A module that
/// cannot be found is skipped with a warning, once.
#[cfg(not(target_arch = "wasm32"))]
fn load_instanced_module(
    registry: &mut ModuleRegistry,
    loaded: &mut BTreeSet<Arc<str>>,
    name: &Arc<str>,
    spec_path: &std::path::Path,
    quiet: bool,
) -> Result<(), PrepareSpecError> {
    if registry.is_standard(name, spec_path) || !loaded.insert(name.clone()) {
        return Ok(());
    }
    match registry.load(name, spec_path) {
        Ok(_) => registry
            .merge_declarations(name, spec_path)
            .map_err(PrepareSpecError::ModuleParse)?,
        Err(ModuleError::NotFound(_)) => {
            if !quiet {
                eprintln!(
                    "  Warning: could not load module {name}: no file {name}.tla in spec directory"
                );
            }
            return Ok(());
        }
        Err(error) => return Err(module_load_error(name, error)),
    }
    let nested: Vec<Arc<str>> = registry
        .get(name)
        .map(|module| {
            module
                .instances
                .iter()
                .filter(|nested| nested.alias.is_some())
                .map(|nested| nested.module_name.clone())
                .collect()
        })
        .unwrap_or_default();
    for module in &nested {
        load_instanced_module(registry, loaded, module, spec_path, quiet)?;
    }
    Ok(())
}

#[cfg(not(target_arch = "wasm32"))]
fn module_load_error(name: &str, error: ModuleError) -> PrepareSpecError {
    let message = error.describe(name);
    match error {
        ModuleError::ParseError(_) | ModuleError::CyclicDependency(_) => {
            PrepareSpecError::ModuleParse(message)
        }
        _ => PrepareSpecError::InstanceError(EvalError::DomainError {
            message,
            span: None,
        }),
    }
}

fn argument_mismatch(name: &str, target: &str, expected: usize, found: usize) -> String {
    format!(
        "substitution '{name} <- {target}': '{target}' takes {found} argument(s) and '{name}' takes {expected}; a constant can only be replaced by a definition with as many"
    )
}

fn substituted_definition<'a>(
    name: &Arc<str>,
    target: &Arc<str>,
    arity: usize,
    defs: &'a Definitions,
) -> Result<&'a (Vec<Arc<str>>, Arc<Expr>), String> {
    let is_operator = defs
        .get(name)
        .is_some_and(|(_, body)| !matches!(body.as_ref(), Expr::ReplacedConstant(..)));
    if is_operator {
        return Err(format!(
            "substitution '{name} <- {target}': '{name}' is a defined operator; only a CONSTANT can be substituted"
        ));
    }
    match defs.get(target) {
        None => Err(format!(
            "substitution '{name} <- {target}': no definition '{target}'"
        )),
        Some((params, _)) if params.len() != arity => {
            Err(argument_mismatch(name, target, arity, params.len()))
        }
        Some(definition) => Ok(definition),
    }
}

fn substituted_value(
    (name, target): (&Arc<str>, &Arc<str>),
    spec: &Spec,
    domains: &mut Env,
    defs: &Definitions,
) -> Result<Value, String> {
    if !defs.contains_key(name) && !defs.contains_key(target) {
        let value = match target.as_ref() {
            "Nat" => Some(Value::IntSet(IntDomain::Nat)),
            "Int" => Some(Value::IntSet(IntDomain::Int)),
            "BOOLEAN" | "STRING" => domains.get(target).cloned(),
            _ if spec.constants.contains(target) => domains.get(target).cloned(),
            _ => None,
        };
        if let Some(value) = value {
            return Ok(value);
        }
    }
    substituted_definition(name, target, 0, defs)?;
    eval(&Expr::Var(target.clone()), domains, defs).map_err(|e| {
        format!("substitution '{name} <- {target}': '{target}' does not evaluate to a constant value: {e}")
    })
}

/// Binds each cfg `Name <- Definition` the caller left unassigned (a `--constant` or a sweep
/// value takes precedence). A constant declared with parameters becomes the operator
/// `Definition` in `defs`, as in TLC. The others take the value of `Definition`, which can
/// also be a constant or a set such as `Nat`, in passes until none makes progress, so a
/// definition may use a constant substituted after it in the cfg. One that varies in the
/// search ([`crate::eval::varies_in_search`]) stands for the definition in `defs` already
/// ([`apply_config`](crate::config::apply_config)), which must have a value at the first
/// level before the search too, as in TLC. The registers it sets there are not kept.
fn substitute_constants(
    spec: &Spec,
    domains: &mut Env,
    defs: &mut Definitions,
) -> Result<(), PrepareSpecError> {
    let mut operator_definitions = Vec::new();
    let mut pending = Vec::new();
    let mut varying = Vec::new();
    for substitution @ (name, target) in spec
        .constant_substitutions
        .iter()
        .filter(|(name, _)| !domains.contains_key(name))
    {
        match spec.constant_operators.get(name) {
            Some(&arity) => {
                let definition = substituted_definition(name, target, arity, defs)
                    .map_err(PrepareSpecError::ConstantSubstitution)?;
                operator_definitions
                    .push((name.clone(), replaced_operator(name, definition, defs)));
            }
            None => match defs.get(name).map(|(_, body)| body.as_ref()) {
                Some(Expr::ReplacedConstant(..)) => varying.push(substitution),
                _ => pending.push(substitution),
            },
        }
    }
    defs.extend(operator_definitions);
    while !pending.is_empty() {
        let mut waiting = Vec::new();
        for substitution @ (name, target) in pending.iter().copied() {
            match substituted_value((name, target), spec, domains, defs) {
                Ok(value) => {
                    domains.insert(name.clone(), value);
                }
                Err(_) => waiting.push(substitution),
            }
        }
        if waiting.len() == pending.len() {
            substitute_in_one_another(&waiting, spec, domains, defs)
                .map_err(PrepareSpecError::ConstantSubstitution)?;
            break;
        }
        pending = waiting;
    }
    for (name, target) in varying {
        let registers = crate::eval::EffectState::now();
        let value =
            crate::eval::at_level(1, || substituted_value((name, target), spec, domains, defs));
        registers.restore();
        value.map_err(PrepareSpecError::ConstantSubstitution)?;
    }
    Ok(())
}

/// Binds the constants of `substitutions` where the definition of each uses one of them,
/// maybe without needing its value.
fn substitute_in_one_another(
    substitutions: &[&(Arc<str>, Arc<str>)],
    spec: &Spec,
    domains: &mut Env,
    defs: &mut Definitions,
) -> Result<(), String> {
    for (name, target) in substitutions {
        defs.insert(name.clone(), replaced_constant(name, target));
    }
    for (name, target) in substitutions {
        let value = substituted_value((name, target), spec, domains, defs)?;
        domains.insert(name.clone(), value);
    }
    for (name, _) in substitutions {
        defs.remove(name);
    }
    Ok(())
}

/// `definition` for the constant operator `name`, which is evaluated as a replaced constant is
/// if it varies in the search.
fn replaced_operator(
    name: &Arc<str>,
    (params, body): &(Vec<Arc<str>>, Arc<Expr>),
    defs: &Definitions,
) -> (Vec<Arc<str>>, Arc<Expr>) {
    if !crate::eval::varies_in_search(body, defs, &[]) {
        return (params.clone(), body.clone());
    }
    let body = Expr::ReplacedConstant(name.clone(), Box::new((**body).clone()));
    (params.clone(), Arc::new(body))
}

/// The definition of the constant `name` as one that stands for the definition `target`.
pub(crate) fn replaced_constant(name: &Arc<str>, target: &Arc<str>) -> (Vec<Arc<str>>, Arc<Expr>) {
    let definition = Box::new(Expr::Var(target.clone()));
    let body = Expr::ReplacedConstant(name.clone(), definition);
    (Vec::new(), Arc::new(body))
}

/// The definitions of every `INSTANCE` of `spec`, nested ones included, with their
/// `WITH` substitutions applied, loading the instanced modules next to `spec_path`.
#[cfg(not(target_arch = "wasm32"))]
pub fn resolve_spec_instances(
    spec: &Spec,
    spec_path: &std::path::Path,
    quiet: bool,
) -> Result<Result<InstanceResolution, ModuleError>, PrepareSpecError> {
    resolve_run_instances(spec, spec_path, quiet).map(|(_, resolution)| resolution)
}

/// What [`resolve_spec_instances`] gives, with the instances it is of.
#[cfg(not(target_arch = "wasm32"))]
fn resolve_run_instances(
    spec: &Spec,
    spec_path: &std::path::Path,
    quiet: bool,
) -> Result<(Vec<InstanceDecl>, Result<InstanceResolution, ModuleError>), PrepareSpecError> {
    let mut registry = ModuleRegistry::for_spec(spec);
    let mut loaded: BTreeSet<Arc<str>> = BTreeSet::new();
    let mut pending: VecDeque<(InstanceDecl, Vec<Arc<str>>)> = spec
        .instances
        .iter()
        .map(|inst| (inst.clone(), Vec::new()))
        .collect();
    let mut instances = Vec::new();
    while let Some((inst, enclosing)) = pending.pop_front() {
        if registry.is_standard(&inst.module_name, spec_path) {
            instances.push(inst);
            continue;
        }
        if enclosing.contains(&inst.module_name) {
            let error = match crate::modules::import_cycle(&inst.module_name, spec_path) {
                Some(cycle) => ModuleError::CyclicDependency(cycle),
                None => ModuleError::cycle(&enclosing, &inst.module_name),
            };
            return Err(module_load_error(&inst.module_name, error));
        }
        load_instanced_module(
            &mut registry,
            &mut loaded,
            &inst.module_name,
            spec_path,
            quiet,
        )?;
        if let Some(module) = registry.get(&inst.module_name) {
            let within: Vec<Arc<str>> = enclosing
                .iter()
                .cloned()
                .chain(std::iter::once(inst.module_name.clone()))
                .collect();
            pending.extend(
                declared_instances(&inst, module, &registry, &spec.vars)
                    .into_iter()
                    .map(|nested| (nested, within.clone())),
            );
        }
        instances.push(inst);
    }
    let interfaces =
        crate::modules::instance_interfaces(&instances, spec_path, &spec.operator_overrides);
    let resolution = resolve_instance_list(&instances, &spec.vars, &registry, &interfaces);
    Ok((instances, resolution))
}

/// Makes the instances of `spec`, whose definitions are `defs`, those of the run.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn load_instances(
    spec: &Spec,
    defs: &Definitions,
    spec_path: &std::path::Path,
    quiet: bool,
) -> Result<(), PrepareSpecError> {
    if spec.instances.is_empty() {
        return Ok(());
    }
    let (instances, resolution) = resolve_run_instances(spec, spec_path, quiet)?;
    match resolution {
        Ok(mut resolution) => {
            let (static_instances, param_instances, _) = &mut resolution;
            crate::scopes::separate_instances(spec, defs, static_instances, param_instances);
            let total = static_instances
                .keys()
                .chain(param_instances.keys())
                .filter(|alias| {
                    !alias
                        .split('!')
                        .any(crate::substitution::InstanceAbstraction::is_abstract_key)
                        && !crate::ast::is_used_alias(alias)
                })
                .count();
            if total > 0 && !quiet {
                eprintln!("  Resolved {} instance(s)", total);
            }
            let varying = varying_let_instances(&instances, &resolution, spec, spec_path);
            let (static_instances, param_instances, abstract_states) = resolution;
            set_resolved_instances(static_instances);
            set_parameterized_instances(param_instances);
            crate::eval::set_varying_instances(varying);
            crate::eval::set_resolved_abstract_states(abstract_states);
            crate::scopes::load_renamed_instances(spec, defs);
            let written = defs.values().map(|(_, body)| body.as_ref());
            let run = spec.init.iter().chain(&spec.next).chain(&spec.invariants);
            if let Some(message) = crate::eval::rejected_argument_of_run(written.chain(run)) {
                return Err(PrepareSpecError::ModuleParse(message));
            }
        }
        Err(e) => {
            if !quiet {
                eprintln!("  Warning: could not resolve instances: {:?}", e);
            }
        }
    }
    Ok(())
}

/// Whether a side effect is written in `defs` or in the instances of the run. The parser knows
/// of those of other modules once [`crate::modules::merge_extended_declarations`] has read them,
/// which a caller of the library may leave out.
#[cfg(not(target_arch = "wasm32"))]
fn loaded_have_side_effect(defs: &Definitions) -> bool {
    let of_instances = crate::eval::definitions_of_instances();
    let bodies = defs.values().map(|(_, body)| body);
    bodies
        .chain(of_instances.iter().map(|(_, body)| body))
        .any(|body| crate::eval::visit_subexpressions(body, &crate::eval::runs_effect))
}

/// The constants and definitions of `spec` once its modules are loaded and its
/// ASSUMEs hold. `checks_deadlock` is the run's deadlock setting, which
/// `TLCGet("config").deadlock` reports to the ASSUMEs and to every evaluation
/// after them.
pub fn prepare_spec(
    spec: &Spec,
    domains: &Env,
    checks_deadlock: bool,
    #[cfg(not(target_arch = "wasm32"))] spec_path: Option<&PathBuf>,
    #[cfg(not(target_arch = "wasm32"))] quiet: bool,
) -> Result<(Env, Definitions), PrepareSpecError> {
    crate::eval::set_checks_deadlock(checks_deadlock);
    crate::eval::set_constants_are_named(spec.has_side_effect());
    crate::eval::clear_resolved_instances();
    let user_constants = domains.clone();
    let mut domains = Env::new();
    stdlib::load_builtins(&mut domains);
    for (k, v) in user_constants
        .into_iter()
        .filter(|(name, _)| spec.constants.contains(name) || !spec.theorem_names.contains(name))
    {
        domains.insert(k, v);
    }

    let mut extended_defs: Definitions = BTreeMap::new();
    let mut is_merged = true;
    #[cfg(not(target_arch = "wasm32"))]
    if let Some(spec_path) = spec_path {
        let mut registry = ModuleRegistry::for_spec(spec);
        let mut ancestors: Vec<Arc<str>> = Vec::new();
        for module in &spec.extends {
            if registry.is_standard(module, spec_path) {
                continue;
            }
            is_merged &= load_module_extends(
                module,
                spec_path,
                &mut registry,
                &mut extended_defs,
                &mut ancestors,
                &spec.definitions,
            )?;
        }
    }
    #[cfg(not(target_arch = "wasm32"))]
    let resolves_modules = spec_path.is_some();
    #[cfg(target_arch = "wasm32")]
    let resolves_modules = false;
    if !resolves_modules {
        extended_defs.extend(spec.nested_imports());
        is_merged = extended_defs
            .keys()
            .all(|name| spec.definitions.contains_key(name));
    }
    let mut defs = spec.definitions.clone();
    if !is_merged {
        extended_defs.extend(defs.clone());
        let mut merged = Spec {
            definitions: extended_defs,
            ..spec.clone()
        };
        crate::scopes::separate_names(&mut merged);
        merged.definitions.extend(defs);
        defs = merged.definitions;
    }

    crate::config::bind_model_value_names(&mut domains, spec, &defs);

    #[cfg(not(target_arch = "wasm32"))]
    let unimported = unknown_operator(spec, spec_path.map(|p| p.as_path()));
    #[cfg(target_arch = "wasm32")]
    let unimported = unknown_operator(spec);
    if let Some(message) = unimported {
        return Err(PrepareSpecError::ModuleParse(message));
    }

    #[cfg(not(target_arch = "wasm32"))]
    if let Some(spec_path) = spec_path {
        load_instances(spec, &defs, spec_path, quiet)?;
        if !spec.has_side_effect() {
            crate::eval::set_constants_are_named(loaded_have_side_effect(&defs));
        }
    }

    substitute_constants(spec, &mut domains, &mut defs)?;

    let missing: Vec<_> = spec
        .unassigned_constants(&domains)
        .into_iter()
        .map(|name| crate::ast::name_shown(name).into())
        .collect();
    if !missing.is_empty() {
        return Err(PrepareSpecError::MissingConstants(missing));
    }

    let kept =
        (!spec.assumes.is_empty()).then(|| crate::eval::keep_while_assuming(&spec.assumes, &defs));
    for (idx, assume) in spec.assumes.iter().enumerate() {
        match eval(assume, &mut domains, &defs) {
            Ok(Value::Bool(true)) => {}
            Ok(Value::Bool(false)) => return Err(PrepareSpecError::AssumeViolation(idx)),
            Ok(other) => {
                return Err(PrepareSpecError::AssumeError(
                    idx,
                    EvalError::type_mismatch_ctx("Bool", other, "ASSUME evaluation"),
                ));
            }
            Err(e) => return Err(PrepareSpecError::AssumeError(idx, e)),
        }
    }
    drop(kept);

    Ok((domains, defs))
}

/// Whether some liveness property is checked. Without one, the fairness and the other
/// temporal formulas the specification assumes are not needed, and not evaluated.
fn needs_liveness_check(spec: &Spec, config: &CheckerConfig) -> bool {
    config.check_liveness && !spec.liveness_properties.is_empty()
}

/// The error [`check`] would report as `liveness_property_error`, found without a
/// state search: under the tableau engine every liveness property is translated, and
/// its tableau built, before exploring, and under both the specification's temporal
/// assumptions are translated. `None` when there is none, or when the spec
/// cannot be prepared (missing constants, say), a failure `check` reports itself.
#[cfg(not(target_arch = "wasm32"))]
pub fn liveness_property_error(
    spec: &Spec,
    domains: &Env,
    config: &CheckerConfig,
) -> Option<String> {
    if !needs_liveness_check(spec, config) {
        return None;
    }
    let (domains, defs) = prepare_spec(
        spec,
        domains,
        !config.allow_deadlock,
        config.spec_path.as_ref(),
        config.quiet,
    )
    .ok()?;
    match config.liveness_engine {
        LivenessEngine::Tableau => tableau_properties(spec, &domains, &defs).err(),
        LivenessEngine::Legacy => translate_assumptions(spec, &domains, &defs).err(),
    }
}

pub fn check(spec: &Spec, domains: &Env, config: &CheckerConfig) -> CheckResult {
    crate::eval::reset_tlc_state();
    crate::eval::reset_user_notes();
    crate::eval::with_state_vars(&spec.vars, || check_with_state_vars(spec, domains, config))
}

fn check_with_state_vars(spec: &Spec, domains: &Env, config: &CheckerConfig) -> CheckResult {
    let _engine = crate::eval::EngineOverride::new(
        config.use_inference_engine,
        config.allow_unassigned_stutter,
    );
    crate::eval::set_enum_caps(crate::eval::EnumCaps {
        powerset: config.max_powerset,
        permutations: config.max_permutations,
        subbag: config.max_subbag_copies,
    });
    #[cfg(not(target_arch = "wasm32"))]
    let prep = crate::modules::sharing_module_parses(|| {
        prepare_spec(
            spec,
            domains,
            !config.allow_deadlock,
            config.spec_path.as_ref(),
            config.quiet,
        )
    });
    #[cfg(target_arch = "wasm32")]
    let prep = prepare_spec(spec, domains, !config.allow_deadlock);
    let substituted_constants: BTreeMap<Arc<str>, Arc<str>> = spec
        .constant_substitutions
        .iter()
        .filter(|(name, _)| !domains.contains_key(name))
        .cloned()
        .collect();
    let (domains, defs) = match prep {
        Ok(r) => r,
        Err(e) => return CheckResult::PrepareError(e),
    };
    let mentions_enabled = crate::eval::spec_mentions_enabled(spec, &defs)
        || config
            .state_constraints
            .iter()
            .chain(&config.action_constraints)
            .chain(&config.view)
            .chain(config.symmetry_definition.iter().map(|(_, expr, _)| expr))
            .chain(config.postconditions.iter().map(|post| &post.expr))
            .any(crate::eval::mentions_enabled);
    crate::eval::with_enabled_in_run(mentions_enabled, || {
        if config.postconditions.is_empty() {
            return check_prepared(spec, domains, defs, substituted_constants, config, None);
        }
        if let Some(constant) = constant_postcondition(spec, config, &domains, &defs) {
            return CheckResult::PrepareError(PrepareSpecError::ConstantPostcondition(
                constant.name.clone(),
            ));
        }
        let result = check_prepared(
            spec,
            domains.clone(),
            defs.clone(),
            substituted_constants,
            config,
            None,
        );
        check_postconditions(result, &config.postconditions, &domains, &defs)
    })
}

/// The first `POSTCONDITION` that is a constant expression, which says nothing about
/// the search: it reads no state variable, statistic or `TLCSet` register, writes no
/// register, and is TRUE or FALSE.
fn constant_postcondition<'a>(
    spec: &Spec,
    config: &'a CheckerConfig,
    constants: &Env,
    defs: &Definitions,
) -> Option<&'a Postcondition> {
    config.postconditions.iter().find(|postcondition| {
        !reads_variables(&postcondition.expr, &spec.vars, defs)
            && !crate::eval::uses_search_data(&postcondition.expr, defs)
            && matches!(
                eval(&postcondition.expr, &mut constants.clone(), defs),
                Ok(Value::Bool(_))
            )
    })
}

/// `result` with the first of `postconditions` that does not hold. They are evaluated
/// when the search ran to its end or found a violation, not when it stopped at an
/// evaluation error or a limit.
fn check_postconditions(
    result: CheckResult,
    postconditions: &[Postcondition],
    constants: &Env,
    defs: &Definitions,
) -> CheckResult {
    let failure = |stats: &CheckStats| {
        update_checker_stats(EvalCheckerStats {
            distinct: stats.distinct_states as i64,
            level: 0,
            diameter: stats.max_depth_reached.max(1) as i64,
            queue: stats.states_left_on_queue as i64,
            duration: RunTime::Seconds(stats.elapsed_secs as i64),
            generated: stats.states_generated as i64,
        });
        first_failing_postcondition(postconditions, constants.clone(), defs)
    };
    let with_failure = |mut stats: CheckStats| {
        stats.postcondition_failure = failure(&stats);
        stats
    };
    match result {
        CheckResult::Ok(stats) if stats.violation_count == 0 => match failure(&stats) {
            Some(failure) => CheckResult::PostconditionFailure(failure, stats),
            None => CheckResult::Ok(stats),
        },
        CheckResult::Ok(stats) => CheckResult::Ok(with_failure(stats)),
        CheckResult::InvariantViolation(violation, stats) => {
            CheckResult::InvariantViolation(violation, with_failure(stats))
        }
        CheckResult::RefinementViolation(violation, stats) => {
            CheckResult::RefinementViolation(violation, with_failure(stats))
        }
        CheckResult::LivenessViolation(violation, stats) => {
            CheckResult::LivenessViolation(violation, with_failure(stats))
        }
        CheckResult::PropertyViolation(violation, stats) => {
            CheckResult::PropertyViolation(violation, with_failure(stats))
        }
        CheckResult::Deadlock(trace, actions, stats) => {
            CheckResult::Deadlock(trace, actions, with_failure(stats))
        }
        unfinished => unfinished,
    }
}

fn first_failing_postcondition(
    postconditions: &[Postcondition],
    mut constants: Env,
    defs: &Definitions,
) -> Option<PostconditionFailure> {
    postconditions.iter().find_map(|postcondition| {
        let error = match eval(&postcondition.expr, &mut constants, defs) {
            Ok(Value::Bool(true)) => return None,
            Ok(Value::Bool(false)) => None,
            Ok(other) => Some(EvalError::TypeMismatch {
                expected: "Bool",
                got: other,
                context: Some("postcondition"),
                span: None,
            }),
            Err(error) => Some(error),
        };
        Some(PostconditionFailure {
            name: postcondition.name.clone(),
            error,
        })
    })
}

/// [`check`] of `spec` once prepared into `domains` and `defs`.
fn check_prepared(
    spec: &Spec,
    domains: Env,
    defs: Definitions,
    substituted_constants: BTreeMap<Arc<str>, Arc<str>>,
    config: &CheckerConfig,
    limits: Option<&StateLimits>,
) -> CheckResult {
    let effects_before = crate::eval::EffectState::now();
    let mut held = HeldStates::default();
    let _constant_expressions = crate::eval::keep_constant_expressions(
        spec.init
            .iter()
            .chain(&spec.next)
            .chain(&spec.invariants)
            .chain(spec.safety_properties.iter().map(SafetyProperty::expr))
            .chain(&config.state_constraints)
            .chain(&config.action_constraints),
        &defs,
    );
    let mut symmetric_sets: Vec<BTreeSet<Value>> = Vec::new();
    for sym_const in &config.symmetric_constants {
        if let Some(Value::Set(elements)) = domains.get(sym_const) {
            let non_model: Vec<String> = elements
                .iter()
                .filter(|e| !matches!(e, Value::Model(_)))
                .map(format_value)
                .collect();
            if !non_model.is_empty() {
                return CheckResult::PrepareError(PrepareSpecError::NonModelValueSymmetry(
                    sym_const.clone(),
                    non_model,
                ));
            }
            symmetric_sets.push(elements.as_ref().clone());
        } else if !config.quiet {
            let available: Vec<_> = spec.constants.iter().map(|c| c.as_ref()).collect();
            eprintln!(
                "  Warning: --symmetry '{}' does not match any set constant (available: {})",
                sym_const,
                if available.is_empty() {
                    "none".to_string()
                } else {
                    available.join(", ")
                }
            );
        }
    }
    if let Some((name, definition, arguments)) = &config.symmetry_definition {
        match symmetry_of_definition(
            name,
            definition,
            *arguments,
            &TlcScope {
                constants: &domains,
                defs: &defs,
                substituted: &substituted_constants,
            },
            &spec.vars,
            config.quiet,
        ) {
            Ok(Some(sets)) => symmetric_sets.extend(sets),
            Ok(None) => {}
            Err(error) => return CheckResult::PrepareError(error),
        }
    }
    let mut symmetry = SymmetryConfig::new();
    for set in merged_sets(symmetric_sets) {
        symmetry.add_symmetric_set(set);
    }
    if !symmetry.is_empty() && !config.quiet {
        let sources: Vec<String> = config
            .symmetric_constants
            .iter()
            .map(|constant| constant.to_string())
            .chain(
                config
                    .symmetry_definition
                    .iter()
                    .map(|(name, _, _)| format!("SYMMETRY {name}")),
            )
            .collect();
        eprintln!("  Symmetry reduction enabled for: {}", sources.join(", "));
    }

    set_initial_states(0);
    update_checker_stats(EvalCheckerStats::new());

    let constant_init = match spec.vars.is_empty() {
        true => match check_constant_module(spec, config, &domains, &defs) {
            Ok(init) => Some(init),
            Err(error) => return CheckResult::PrepareError(error),
        },
        false => None,
    };
    let unjudged = match UnjudgedConstraints::after_judging_others(spec, config, &domains, &defs) {
        Ok(unjudged) => unjudged,
        Err(error) => return CheckResult::PrepareError(error),
    };
    if let Err(error) = refuse_constant_view(spec, config, &domains, &defs) {
        return CheckResult::PrepareError(error);
    }
    let no_state = Expr::Lit(Value::Bool(false));
    let init_expr = match (&constant_init, spec.init.as_ref()) {
        (Some(Some(init)), _) => init,
        (Some(None), _) => &no_state,
        (None, Some(e)) => e,
        (None, None) => {
            return CheckResult::PrepareError(PrepareSpecError::MissingInit);
        }
    };
    let next_expr = match (spec.next.as_ref(), &constant_init) {
        (Some(e), _) => e,
        (None, Some(None)) => &no_state,
        (None, _) => {
            return CheckResult::NextError(
                EvalError::DomainError {
                    message: "missing Next definition".to_string(),
                    span: None,
                },
                vec![],
                vec![],
                None,
                CheckStats::default(),
            );
        }
    };

    let trace = loads_tlcext(&defs).then(|| track_trace(&spec.vars, !symmetry.is_empty()));

    if !config.quiet {
        eprintln!("  Computing initial states...");
    }
    let base_env: Env = domains.clone();
    let invariants = Invariants::new(spec, &base_env, &defs);
    let view = config
        .view
        .as_ref()
        .map(|expr| StateView::new(expr, &base_env, &symmetry));
    if view.as_ref().is_some_and(StateView::leaves_renamings_out) && !config.quiet {
        eprintln!(
            "  Warning: the SYMMETRY group has more than {MAX_VIEW_RENAMINGS} renamings, so a \
             VIEW is taken of each representative state rather than minimized over its \
             renamings: states whose views differ only by a renaming may be counted \
             separately, and the search may find more states than TLC"
        );
    }
    forget_hashes();
    let mut states = FoundStates::new(view);
    let asks_each_copy = config
        .view
        .iter()
        .chain(&config.state_constraints)
        .chain(&config.action_constraints)
        .any(|expr| {
            crate::eval::varies_within_step(expr, &defs)
                || config.use_inference_engine
                    && config.view.is_some()
                    && evaluation_is_observable(expr, &defs)
        });
    let init_properties: Vec<(&Arc<str>, &Expr)> = spec
        .safety_properties
        .iter()
        .filter_map(|property| match property {
            SafetyProperty::Init { name, predicate } => Some((name, predicate)),
            SafetyProperty::Action { .. } => None,
        })
        .collect();
    let init_properties_vary = init_properties
        .iter()
        .any(|(_, predicate)| crate::eval::varies_within_step(predicate, &defs));
    let invariants_vary = spec
        .invariants
        .iter()
        .any(|invariant| crate::eval::varies_within_step(invariant, &defs));
    let asks_each_initial = asks_each_copy || init_properties_vary || invariants_vary;

    let conditions = Conditions::new(&spec.vars, &defs);
    let constraint_parts: Vec<Option<Condition>> = (config.state_constraints.iter())
        .map(|constraint| conditions.condition(constraint))
        .collect();
    let stored_states_pass = !config.state_constraints.is_empty()
        && config.action_constraints.is_empty()
        && constraint_parts.iter().all(Option::is_some)
        && symmetry.is_empty();
    let state_passes_constraints =
        |state: &State, reusable_env: &mut Env| -> Result<bool, EvalError> {
            if config.state_constraints.is_empty() {
                return Ok(true);
            }
            for (i, var) in spec.vars.iter().enumerate() {
                if let Some(val) = state.values.get(i) {
                    reusable_env.insert(var.clone(), val.clone());
                }
            }
            let constraints = config.state_constraints.iter().zip(&constraint_parts);
            for (index, (constraint, parts)) in constraints.enumerate() {
                let known = parts
                    .as_ref()
                    .and_then(|parts| conditions.value(parts, reusable_env));
                match known.map_or_else(|| eval(constraint, reusable_env, &defs), Ok) {
                    Ok(Value::Bool(true)) => continue,
                    Ok(Value::Bool(false)) => {
                        unjudged.note_false(index);
                        return Ok(false);
                    }
                    Ok(other) => {
                        return Err(EvalError::type_mismatch_ctx("Bool", other, "CONSTRAINT"));
                    }
                    Err(e) => return Err(e),
                }
            }
            Ok(true)
        };

    let mut constraint_env = if config.state_constraints.is_empty() {
        Env::new()
    } else {
        base_env.clone()
    };

    let mut initial_emissions: BTreeMap<usize, Emission> = BTreeMap::new();
    let generated = if asks_each_initial {
        let constraint_env = RefCell::new(&mut constraint_env);
        let is_within = |transition: &Transition| {
            state_passes_constraints(&transition.state, &mut constraint_env.borrow_mut())
                .map_err(|e| (SuccessorCheck::Constraint, e))
        };
        let violated_properties = |transition: &Transition| {
            violated_init_property(&init_properties, spec, &transition.state, &base_env, &defs)
        };
        let checks = GeneratedChecks {
            spec,
            config,
            defs: &defs,
            invariants: &invariants,
            symmetry: &symmetry,
            states: &states,
            level: 1,
            kept_diameter: 1,
            queued: 0,
            generated_before: 0,
            run_time: RunTime::Seconds(0),
            is_within: &is_within,
            violated_properties: init_properties_vary.then_some(&violated_properties),
            found: GeneratedStates::default(),
        };
        let observe = |transition: &Transition, _: &[usize]| {
            Ok(match checks.check(transition) {
                true => Observed::Stop,
                false => Observed::Keep,
            })
        };
        let generated =
            observed_initial_states(init_expr, &spec.vars, &domains, &defs, Some(&observe));
        initial_emissions = checks.found.into_emissions();
        generated.map(|initial| InitialStates {
            states: initial_emissions
                .values()
                .map(|emission| emission.transition.state.clone())
                .collect(),
            first_generated_at: initial_emissions.keys().copied().collect(),
            generated: initial.generated,
        })
    } else {
        observed_initial_states(init_expr, &spec.vars, &domains, &defs, None)
    };
    let Generated {
        found: generated,
        error: init_error,
    } = generated;
    let initial = generated.states;
    let initial_states_generated = generated.generated;
    if !config.quiet && init_error.is_none() {
        let found = match asks_each_initial {
            true => initial.iter().collect::<HashSet<_>>().len(),
            false => initial.len(),
        };
        eprintln!("  Found {found} initial states");
    }

    if initial.is_empty() && !spec.vars.is_empty() && init_error.is_none() {
        if spec.specification_init.is_some()
            && let Err(error) = init_without_constants(spec, &domains, &defs)
        {
            return CheckResult::PrepareError(error);
        }
        if !has_no_behavior(init_expr, spec, &domains, &defs, config) {
            return CheckResult::NoInitialStates;
        }
    }

    if !config.quiet && init_error.is_none() {
        let limit_desc = match (config.max_states, config.quick_mode) {
            (Some(limit), true) => format!("limit: {limit} states, quick mode"),
            (Some(limit), false) => format!("limit: {limit} states"),
            (None, _) => "no state limit".to_string(),
        };
        eprintln!("  Starting exploration ({limit_desc})...");
    }

    #[cfg(not(target_arch = "wasm32"))]
    let start_time = Instant::now();
    #[cfg(not(target_arch = "wasm32"))]
    let elapsed_secs = || start_time.elapsed().as_secs_f64();
    #[cfg(target_arch = "wasm32")]
    let elapsed_secs = || 0.0_f64;
    #[cfg(not(target_arch = "wasm32"))]
    let run_time = RunTime::Since(start_time);
    #[cfg(target_arch = "wasm32")]
    let run_time = RunTime::Seconds(0);

    let mut parent: Vec<Option<usize>> = Vec::new();
    let mut parent_action: Vec<Option<Arc<str>>> = Vec::new();
    let mut queue: VecDeque<(usize, usize)> = VecDeque::new();

    let needs_liveness_check = needs_liveness_check(spec, config);

    #[cfg(not(target_arch = "wasm32"))]
    let exports_graph = config.export_dot_path.is_some() || config.export_dot_string;
    #[cfg(target_arch = "wasm32")]
    let exports_graph = config.export_dot_string;
    let collect_edges = exports_graph || needs_liveness_check;
    let mut all_edges: Vec<EdgeList> = Vec::new();
    let mut merged_initial = false;
    let mut renamed_successors: HashMap<(usize, usize), State> = HashMap::new();
    let mut stats = CheckStats {
        states_explored: 0,
        transitions: 0,
        transitions_by_action: BTreeMap::new(),
        max_depth_reached: 0,
        elapsed_secs: 0.0,
        violation_count: 0,
        violation_traces: Vec::new(),
        violations_by_invariant: Vec::new(),
        property_stats: Vec::new(),
        dot_graph: None,
        properties_checked: Vec::new(),
        violations_by_property: Vec::new(),
        property_violation_traces: Vec::new(),
        states_generated: initial_states_generated,
        distinct_states: 0,
        states_left_on_queue: 0,
        postcondition_failure: None,
    };
    let init_error = match init_error {
        Some(e) if initial.is_empty() => return CheckResult::InitError(e, stats),
        other => other,
    };

    let primed_vars = make_primed_names(&spec.vars);
    let mut reusable_env = base_env.clone();

    let refinement = match &config.check_refinement {
        Some(alias) => {
            if !config.symmetric_constants.is_empty() || config.symmetry_definition.is_some() {
                return CheckResult::PrepareError(PrepareSpecError::RefinementConfigError(
                    "--check-refinement cannot be combined with --symmetry: symmetry reduction \
                     prunes symmetric transitions, so a refinement violation on a pruned sibling \
                     could be missed"
                        .to_string(),
                ));
            }
            match crate::refinement::RefinementSpec::resolve(alias, spec, &defs) {
                Ok(resolved) => Some(resolved),
                Err(message) => {
                    return CheckResult::PrepareError(PrepareSpecError::RefinementConfigError(
                        message,
                    ));
                }
            }
        }
        None => None,
    };

    let mut action_properties: Vec<ActionPropertyCheck> = Vec::new();
    for property in &spec.safety_properties {
        if let SafetyProperty::Action { name, formula } = property
            && let Err(e) = expand_action_property(
                name,
                formula,
                Origin::Written,
                &spec.vars,
                &domains,
                &defs,
                &mut action_properties,
            )
        {
            return CheckResult::InitError(e, stats);
        }
    }
    let action_properties =
        ActionProperties::new(action_properties, &defs, config.continue_on_violation);
    let asks_each_successor = asks_each_copy || action_properties.vary;
    let mut successor_env = if action_properties.checks.is_empty() {
        Env::new()
    } else {
        base_env.clone()
    };

    let tableau_properties = if needs_liveness_check
        && config.liveness_engine == LivenessEngine::Tableau
    {
        match tableau_properties(spec, &domains, &defs) {
            Ok(properties) => properties,
            Err(message) => {
                return CheckResult::PrepareError(PrepareSpecError::LivenessProperty(message));
            }
        }
    } else {
        if needs_liveness_check && let Err(message) = translate_assumptions(spec, &domains, &defs) {
            return CheckResult::PrepareError(PrepareSpecError::LivenessProperty(message));
        }
        Vec::new()
    };

    let mut violation_counts_by_inv: Vec<usize> = vec![0; spec.invariants.len()];
    let mut property_violation_counts: BTreeMap<Arc<str>, usize> = BTreeMap::new();
    let mut excluded_successors: Vec<Vec<State>> = Vec::new();
    let read_registers = registers_read_by_fairness(spec, &defs);
    let keeps_registers = needs_liveness_check && !read_registers.is_empty();
    let mut registers = RegisterHistory::default();
    let max_violation_traces: usize = 10;
    let stats_at_error = |mut stats: CheckStats,
                          diameter: usize,
                          by_invariant: &[usize],
                          by_property: &BTreeMap<Arc<str>, usize>| {
        stats.elapsed_secs = elapsed_secs();
        stats.max_depth_reached = stats.max_depth_reached.max(diameter);
        record_violation_breakdown(&mut stats, by_invariant, &spec.invariant_names, by_property);
        stats
    };

    let count_exprs: Vec<(Arc<str>, Expr)> = config
        .count_properties
        .iter()
        .filter_map(|name| match defs.get(name) {
            Some((_, expr)) if let Expr::Unparsed(unparsed) = expr.as_ref() => {
                if !config.quiet {
                    eprintln!("  Warning: count property skipped: {unparsed}");
                }
                None
            }
            Some((params, expr)) if params.is_empty() => Some((name.clone(), (**expr).clone())),
            Some(_) => {
                if !config.quiet {
                    eprintln!("  Warning: '{}' has parameters, skipping", name);
                }
                None
            }
            None => {
                if !config.quiet {
                    eprintln!("  Warning: '{}' not found in definitions, skipping", name);
                }
                None
            }
        })
        .collect();

    stats.property_stats = count_exprs
        .iter()
        .map(|(name, _)| PropertyStats {
            name: name.clone(),
            satisfied: 0,
            violated: 0,
            errors: 0,
            first_error: None,
            depth_satisfied: BTreeMap::new(),
            depth_total: BTreeMap::new(),
        })
        .collect();

    let reconstruct_trace = |state_idx: usize,
                             states: &FoundStates<'_>,
                             parent: &[Option<usize>],
                             parent_action: &[Option<Arc<str>>]|
     -> (Vec<State>, Vec<Option<Arc<str>>>) {
        let mut trace = Vec::new();
        let mut actions = Vec::new();
        let mut idx = Some(state_idx);
        while let Some(i) = idx {
            let Some(state) = states.get(i) else {
                break;
            };
            trace.push(state.clone());
            actions.push(parent_action[i].clone());
            idx = parent[i];
        }
        trace.reverse();
        actions.reverse();
        (trace, actions)
    };
    let leftover_trace = |state_idx: usize,
                          states: &FoundStates<'_>,
                          parent: &[Option<usize>],
                          parent_action: &[Option<Arc<str>>],
                          reached: Transition|
     -> Steps {
        let (mut trace, mut actions) = reconstruct_trace(state_idx, states, parent, parent_action);
        trace.push(reached.state);
        actions.push(reached.action);
        (trace, actions)
    };

    let do_export = |states: &FoundStates<'_>,
                     parent: &[Option<usize>],
                     error_state: Option<usize>,
                     all_edges: &[EdgeList]|
     -> Option<String> {
        if !exports_graph {
            return None;
        }
        let trace_path: Vec<usize> = if let Some(idx) = error_state {
            let mut path = Vec::new();
            let mut current = Some(idx);
            while let Some(i) = current {
                path.push(i);
                current = parent[i];
            }
            path.reverse();
            path
        } else {
            Vec::new()
        };
        let dot_ctx = DotExport {
            states: &states.list(),
            parents: parent,
            vars: &spec.vars,
            error_state,
            all_edges,
            trace_path: &trace_path,
            mode: config.dot_mode,
        };
        #[cfg(not(target_arch = "wasm32"))]
        if let Some(ref path) = config.export_dot_path {
            match File::create(path) {
                Ok(file) => {
                    let mut writer = BufWriter::new(file);
                    if let Err(e) = export_dot(&dot_ctx, &mut writer) {
                        eprintln!("  Failed to write DOT export: {}", e);
                    } else {
                        eprintln!("  Exported state graph to {}", path.display());
                    }
                }
                Err(e) => eprintln!("  Failed to create DOT file: {}", e),
            }
        }
        if config.export_dot_string {
            let mut buf = Vec::new();
            if export_dot(&dot_ctx, &mut buf).is_ok() {
                return String::from_utf8(buf).ok();
            }
        }
        None
    };

    let mut kept_diameter: usize = 1;
    for (state, first_generated_at) in initial.into_iter().zip(generated.first_generated_at) {
        let initial_generated = first_generated_at + 1;
        set_initial_states(initial_generated);
        update_checker_stats(EvalCheckerStats {
            distinct: states.len() as i64,
            level: 1,
            diameter: kept_diameter as i64,
            queue: queue.len() as i64,
            duration: run_time,
            generated: initial_generated as i64,
        });
        let (within_constraints, view_key, verdict, violated_properties) =
            match initial_emissions.remove(&first_generated_at) {
                Some(Emission {
                    outcome: Some(Checked::Failed(_, e)),
                    ..
                }) => {
                    return CheckResult::InitError(
                        e,
                        stats_at_error(
                            stats,
                            kept_diameter,
                            &violation_counts_by_inv,
                            &property_violation_counts,
                        ),
                    );
                }
                Some(emission) => {
                    let verdict = match emission.outcome {
                        Some(Checked::Invariants(verdict)) => Some(verdict),
                        _ => None,
                    };
                    let Emission {
                        within,
                        view_key,
                        violated_properties,
                        ..
                    } = emission;
                    (within, view_key, verdict, violated_properties)
                }
                None => match state_passes_constraints(&state, &mut constraint_env) {
                    Ok(passes) => (passes, None, None, None),
                    Err(e) => {
                        return CheckResult::InitError(
                            e,
                            stats_at_error(
                                stats,
                                kept_diameter,
                                &violation_counts_by_inv,
                                &property_violation_counts,
                            ),
                        );
                    }
                },
            };
        if let Err(error) = unjudged.judge(spec, &domains, &defs) {
            return CheckResult::PrepareError(error);
        }
        let (stored_idx, is_new) = if within_constraints {
            let canonical = symmetry.canonicalize(&state).into_owned();
            let (idx, is_new) = match states.insert(canonical, view_key, &spec.vars, &defs) {
                Ok(inserted) => inserted,
                Err(e) => {
                    return CheckResult::InitError(
                        e,
                        stats_at_error(
                            stats,
                            kept_diameter,
                            &violation_counts_by_inv,
                            &property_violation_counts,
                        ),
                    );
                }
            };
            if is_new {
                parent.push(None);
                parent_action.push(None);
                if let (Some(trace), Some(stored)) = (&trace, states.get(idx)) {
                    trace.record(stored, None);
                }
                if collect_edges {
                    all_edges.push(Vec::new());
                }
                queue.push_back((idx, 1));
                stats.distinct_states = states.len();
                stats.states_left_on_queue = queue.len();
            }
            (Some(idx), is_new)
        } else {
            (None, true)
        };
        if !is_new {
            merged_initial |= stored_idx.and_then(|idx| states.get(idx)) != Some(&state);
            continue;
        }
        update_checker_stats(EvalCheckerStats {
            distinct: states.len() as i64,
            level: 1,
            diameter: 1,
            queue: queue.len() as i64,
            duration: run_time,
            generated: (initial_generated + stats.transitions) as i64,
        });
        let verdict =
            verdict.unwrap_or_else(|| invariants.verdict(&state, config.continue_on_violation));
        for violated in verdict.violated {
            if !config.continue_on_violation {
                stats.elapsed_secs = elapsed_secs();
                stats.max_depth_reached = 1;
                stats.states_generated = initial_generated;
                stats.dot_graph = do_export(&states, &parent, stored_idx, &all_edges);
                return CheckResult::InvariantViolation(
                    Counterexample {
                        trace: vec![state.clone()],
                        actions: vec![None],
                        violated_invariant: violated,
                    },
                    stats,
                );
            }
            record_invariant_violation(
                &mut stats,
                &mut violation_counts_by_inv,
                violated,
                std::slice::from_ref(&state),
                &[None],
                max_violation_traces,
            );
        }
        if let Some(e) = verdict.error {
            let dot = do_export(&states, &parent, stored_idx, &all_edges);
            return CheckResult::InvariantError(
                e,
                vec![state.clone()],
                vec![None],
                dot,
                InvariantState::Initial,
                stats_at_error(
                    stats,
                    kept_diameter,
                    &violation_counts_by_inv,
                    &property_violation_counts,
                ),
            );
        }
        let violated_properties = violated_properties.unwrap_or_else(|| {
            violated_init_property(&init_properties, spec, &state, &base_env, &defs)
        });
        match violated_properties.map(|violated| violated.into_iter().next()) {
            Ok(None) => {}
            Ok(Some(property)) => {
                stats.elapsed_secs = elapsed_secs();
                stats.max_depth_reached = 1;
                stats.states_generated = initial_generated;
                record_violation_breakdown(
                    &mut stats,
                    &violation_counts_by_inv,
                    &spec.invariant_names,
                    &property_violation_counts,
                );
                return CheckResult::PropertyViolation(
                    PropertyViolation {
                        property,
                        kind: PropertyViolationKind::Init,
                        trace: vec![state.clone()],
                        actions: vec![None],
                    },
                    stats,
                );
            }
            Err(e) => {
                return CheckResult::InitError(
                    e,
                    stats_at_error(
                        stats,
                        kept_diameter,
                        &violation_counts_by_inv,
                        &property_violation_counts,
                    ),
                );
            }
        }
        if let Some(refinement) = &refinement {
            match refinement.init_holds(&state, &spec.vars, &base_env, &defs) {
                Ok(true) => {}
                Ok(false) => {
                    stats.elapsed_secs = elapsed_secs();
                    stats.max_depth_reached = 1;
                    stats.states_generated = initial_generated;
                    record_violation_breakdown(
                        &mut stats,
                        &violation_counts_by_inv,
                        &spec.invariant_names,
                        &property_violation_counts,
                    );
                    return CheckResult::RefinementViolation(
                        RefinementViolation {
                            trace: vec![state.clone()],
                            actions: vec![None],
                            alias: refinement.alias(),
                            at_init: true,
                        },
                        stats,
                    );
                }
                Err(e) => {
                    return CheckResult::InitError(
                        e,
                        stats_at_error(
                            stats,
                            kept_diameter,
                            &violation_counts_by_inv,
                            &property_violation_counts,
                        ),
                    );
                }
            }
        }
    }
    if let Some(e) = init_error {
        return CheckResult::InitError(
            e,
            stats_at_error(
                stats,
                kept_diameter,
                &violation_counts_by_inv,
                &property_violation_counts,
            ),
        );
    }

    set_initial_states(initial_states_generated);

    let checks_as_generated = asks_each_successor
        || evaluation_is_observable(next_expr, &defs)
        || spec
            .invariants
            .iter()
            .any(|invariant| evaluation_is_observable(invariant, &defs));
    let mut last_report_secs = 0.0;
    while let Some((current_idx, depth)) = queue.pop_front() {
        stats.states_explored += 1;
        stats.states_left_on_queue = queue.len();
        stats.max_depth_reached = stats.max_depth_reached.max(depth);

        update_checker_stats(EvalCheckerStats {
            distinct: states.len() as i64,
            level: depth as i64,
            diameter: kept_diameter as i64,
            queue: queue.len() as i64,
            duration: run_time,
            generated: stats.states_generated as i64,
        });

        let should_report = matches!(stats.states_explored, 1 | 10 | 100)
            || (stats.states_explored.is_multiple_of(1000)
                && elapsed_secs() >= last_report_secs + SECONDS_BETWEEN_REPORTS);
        if !config.quiet && should_report {
            last_report_secs = elapsed_secs();
            if stats.states_explored == 1 {
                eprintln!("  Exploring states...");
            } else if stats.states_explored <= 100 {
                eprintln!(
                    "  Progress: {} states explored, queue: {}",
                    stats.states_explored,
                    queue.len()
                );
            } else {
                let elapsed = elapsed_secs();
                let rate = stats.states_explored as f64 / elapsed.max(0.001);
                eprintln!(
                    "  {} states explored | {:.0}/s | depth: {} | queue: {}",
                    stats.states_explored,
                    rate,
                    depth,
                    queue.len()
                );
            }
        }

        let mut state_limit = config
            .max_states
            .filter(|&limit| stats.states_explored > limit);
        if let Some(limits) = limits {
            held.measure(&states);
            if let Some(explored) = current_idx.checked_sub(1) {
                all_edges
                    .get(explored)
                    .into_iter()
                    .for_each(|steps| held.add_steps(steps));
            }
            limits.reached.set(held.exceeded(0, limits));
            if limits.reached.get().is_some() {
                state_limit = Some(limits.states);
            }
        }
        if let Some(limit) = state_limit {
            stats.elapsed_secs = elapsed_secs();
            stats.dot_graph = do_export(&states, &parent, None, &all_edges);
            record_violation_breakdown(
                &mut stats,
                &violation_counts_by_inv,
                &spec.invariant_names,
                &property_violation_counts,
            );
            stats.states_explored -= 1;
            stats.states_left_on_queue += 1;
            return CheckResult::MaxStatesExceeded { limit, stats };
        }

        if let Some(limit) = config.max_depth
            && depth > limit
        {
            stats.elapsed_secs = elapsed_secs();
            stats.dot_graph = do_export(&states, &parent, None, &all_edges);
            record_violation_breakdown(
                &mut stats,
                &violation_counts_by_inv,
                &spec.invariant_names,
                &property_violation_counts,
            );
            stats.states_explored -= 1;
            stats.states_left_on_queue += 1;
            return CheckResult::MaxDepthExceeded { limit, stats };
        }

        if let Some(max_secs) = config.max_seconds
            && elapsed_secs() as u64 >= max_secs
        {
            stats.elapsed_secs = elapsed_secs();
            stats.dot_graph = do_export(&states, &parent, None, &all_edges);
            record_violation_breakdown(
                &mut stats,
                &violation_counts_by_inv,
                &spec.invariant_names,
                &property_violation_counts,
            );
            stats.states_explored -= 1;
            stats.states_left_on_queue += 1;
            return CheckResult::MaxTimeExceeded(stats);
        }

        let Some(current) = states.get(current_idx) else {
            return CheckResult::NextError(
                EvalError::DomainError {
                    message: format!("internal: invalid state index {}", current_idx),
                    span: None,
                },
                vec![],
                vec![],
                None,
                stats_at_error(
                    stats,
                    kept_diameter,
                    &violation_counts_by_inv,
                    &property_violation_counts,
                ),
            );
        };
        let mut env = base_env.clone();
        for (i, var) in spec.vars.iter().enumerate() {
            if let Some(val) = current.values.get(i) {
                env.insert(var.clone(), val.clone());
            }
        }
        if let Some(trace) = &trace {
            trace.at_state(current_idx);
        }

        let ctx = EvalContext {
            state_vars: spec.vars.clone(),
        };

        if !count_exprs.is_empty() {
            for (idx, (_name, expr)) in count_exprs.iter().enumerate() {
                let entry = &mut stats.property_stats[idx];
                *entry.depth_total.entry(depth).or_default() += 1;
                match eval_with_context(expr, &mut env, &defs, &ctx) {
                    Ok(Value::Bool(true)) => {
                        entry.satisfied += 1;
                        *entry.depth_satisfied.entry(depth).or_default() += 1;
                    }
                    Ok(Value::Bool(false)) => entry.violated += 1,
                    failed => {
                        entry.errors += 1;
                        entry.first_error.get_or_insert_with(|| match failed {
                            Ok(value) => {
                                format!("the value is not a boolean: {}", format_value(&value))
                            }
                            Err(error) => error.to_string(),
                        });
                    }
                }
            }
        }

        let Some(current) = states.get(current_idx) else {
            continue;
        };
        let passes_constraints =
            |transition: &Transition, constraint_env: &mut Env, step_env: &mut Env| {
                let passes = state_passes_constraints(&transition.state, constraint_env)
                    .map_err(|e| (SuccessorCheck::Constraint, e))?;
                if !passes || config.action_constraints.is_empty() {
                    return Ok(passes);
                }
                if let Some(trace) = &trace {
                    trace.at_successor(false);
                }
                set_checker_level(depth as i64);
                let passes = passes_action_constraints(
                    &config.action_constraints,
                    &unjudged,
                    step_env,
                    &primed_vars,
                    &transition.state,
                    &defs,
                    &ctx,
                )
                .map_err(|e| (SuccessorCheck::ActionConstraint, e));
                if let Some(trace) = &trace {
                    trace.at_successor(true);
                }
                passes
            };
        let mut emissions: BTreeMap<usize, Emission> = BTreeMap::new();
        let produced = RefCell::new(Produced::default());
        let within_limits = |transition: &Transition, _: &[usize]| {
            Ok(limits.map_or(Observed::Keep, |limits| {
                produced.borrow_mut().observe(transition, &held, limits)
            }))
        };
        let generated = match (checks_as_generated, limits) {
            (false, _) => observed_next_states(
                next_expr,
                current,
                &spec.vars,
                &primed_vars,
                &mut reusable_env,
                &defs,
                limits
                    .is_some()
                    .then_some(Observer::OfWalker(&within_limits)),
            ),
            (true, _) => {
                let envs = RefCell::new((&mut constraint_env, &mut env, &mut successor_env));
                let is_within = |transition: &Transition| {
                    let (constraint_env, step_env, _) = &mut *envs.borrow_mut();
                    passes_constraints(transition, constraint_env, step_env)
                };
                let violated_properties = |transition: &Transition| {
                    let (_, step_env, successor_env) = &mut *envs.borrow_mut();
                    if let Some(trace) = &trace {
                        trace.at_successor(false);
                    }
                    set_checker_level(depth as i64);
                    action_properties.violated(
                        step_env,
                        successor_env,
                        &primed_vars,
                        &transition.state,
                        &defs,
                        &ctx,
                    )
                };
                let checks = GeneratedChecks {
                    spec,
                    config,
                    defs: &defs,
                    invariants: &invariants,
                    symmetry: &symmetry,
                    states: &states,
                    level: depth + 1,
                    kept_diameter,
                    queued: queue.len(),
                    generated_before: stats.states_generated,
                    run_time,
                    is_within: &is_within,
                    violated_properties: action_properties.vary.then_some(&violated_properties),
                    found: GeneratedStates::default(),
                };
                let observe = |transition: &Transition, at: &[usize]| {
                    let answer = within_limits(transition, at)?;
                    if answer == Observed::Stop {
                        return Ok(answer);
                    }
                    if let Some(trace) = &trace {
                        trace.at_successor(true);
                    }
                    let stops = checks.check(transition);
                    if let Some(trace) = &trace {
                        trace.at_successor(false);
                    }
                    if stops {
                        return Ok(Observed::Stop);
                    }
                    if limits.is_none() {
                        return Ok(answer);
                    }
                    let is_let_in = asks_each_successor && checks.found.is_first_within(transition);
                    match answer {
                        Observed::Drop if !is_let_in => {
                            checks.found.forget_last();
                            Ok(Observed::Drop)
                        }
                        _ => Ok(Observed::Keep),
                    }
                };
                let generated = observed_next_states(
                    next_expr,
                    current,
                    &spec.vars,
                    &primed_vars,
                    &mut reusable_env,
                    &defs,
                    Some(match asks_each_successor {
                        true => Observer::OfEach(&observe),
                        false => Observer::OfWalker(&observe),
                    }),
                );
                let count = checks.found.count.get();
                emissions = checks.found.into_emissions();
                match asks_each_successor {
                    true => generated.map(|_| successors_by_answer(&emissions, count)),
                    false => generated,
                }
            }
        };
        let Generated {
            found: successors,
            error: next_error,
        } = generated;
        let successors = match asks_each_successor {
            true => successors,
            false => produced.into_inner().count_dropped(successors),
        };

        if let Some(limits) = limits.filter(|limits| limits.reached.get().is_some()) {
            return CheckResult::MaxStatesExceeded {
                limit: limits.states,
                stats,
            };
        }
        if successors.transitions.is_empty() && next_error.is_none() && !config.allow_deadlock {
            let (trace, actions) = reconstruct_trace(current_idx, &states, &parent, &parent_action);
            stats.elapsed_secs = elapsed_secs();
            stats.max_depth_reached = stats.max_depth_reached.max(kept_diameter);
            stats.dot_graph = do_export(&states, &parent, Some(current_idx), &all_edges);
            record_violation_breakdown(
                &mut stats,
                &violation_counts_by_inv,
                &spec.invariant_names,
                &property_violation_counts,
            );
            return CheckResult::Deadlock(trace, actions, stats);
        }

        let generated_before = stats.states_generated;
        for (transition, first_generated_at) in successors
            .transitions
            .into_iter()
            .zip(successors.first_generated_at)
        {
            stats.transitions += 1;
            stats.states_generated = generated_before + first_generated_at + 1;
            if let Some(trace) = &trace {
                trace.at_successor(true);
            }
            *stats
                .transitions_by_action
                .entry(transition.action.clone())
                .or_insert(0) += 1;
            let successor_trace =
                |states: &FoundStates<'_>,
                 parent: &[Option<usize>],
                 parent_action: &[Option<Arc<str>>]| {
                    let (mut trace, mut actions) =
                        reconstruct_trace(current_idx, states, parent, parent_action);
                    trace.push(transition.state.clone());
                    actions.push(transition.action.clone());
                    (trace, actions)
                };
            update_checker_stats(EvalCheckerStats {
                distinct: states.len() as i64,
                level: depth as i64 + 1,
                diameter: kept_diameter as i64,
                queue: queue.len() as i64,
                duration: run_time,
                generated: stats.states_generated as i64,
            });
            if config.continue_on_violation {
                let later = emissions.split_off(&first_generated_at);
                for (_, earlier) in std::mem::replace(&mut emissions, later) {
                    let settled = settle_leftover(
                        earlier,
                        |reached| {
                            leftover_trace(current_idx, &states, &parent, &parent_action, reached)
                        },
                        || do_export(&states, &parent, Some(current_idx), &all_edges),
                    );
                    for leftover in settled {
                        let leftover = match leftover {
                            Ok(leftover) => leftover,
                            Err(failed) => {
                                return failed.ending_with(stats_at_error(
                                    stats,
                                    kept_diameter,
                                    &violation_counts_by_inv,
                                    &property_violation_counts,
                                ));
                            }
                        };
                        leftover.record(
                            &mut stats,
                            &mut violation_counts_by_inv,
                            &mut property_violation_counts,
                            max_violation_traces,
                        );
                    }
                }
            }
            let mut emission = match emissions.remove(&first_generated_at) {
                Some(Emission {
                    outcome: Some(Checked::Failed(check, e)),
                    ..
                }) => {
                    let (trace, actions) = successor_trace(&states, &parent, &parent_action);
                    let dot = do_export(&states, &parent, Some(current_idx), &all_edges);
                    return CheckResult::SuccessorError(
                        check,
                        e,
                        trace,
                        actions,
                        dot,
                        stats_at_error(
                            stats,
                            kept_diameter,
                            &violation_counts_by_inv,
                            &property_violation_counts,
                        ),
                    );
                }
                other => other,
            };
            let violated_as_generated = emission
                .as_mut()
                .and_then(|emission| emission.violated_properties.take());
            let stored_at = match emission {
                None if stored_states_pass => states.position(&transition.state),
                _ => None,
            };
            let within_constraints = match &emission {
                Some(emission) => Ok(emission.within),
                None if stored_at.is_some() => Ok(true),
                None => passes_constraints(&transition, &mut constraint_env, &mut env),
            };
            set_checker_level(depth as i64);
            let within_constraints = match within_constraints {
                Ok(passes) => passes,
                Err((check, e)) => {
                    let (trace, actions) = successor_trace(&states, &parent, &parent_action);
                    let dot = do_export(&states, &parent, Some(current_idx), &all_edges);
                    return CheckResult::SuccessorError(
                        check,
                        e,
                        trace,
                        actions,
                        dot,
                        stats_at_error(
                            stats,
                            kept_diameter,
                            &violation_counts_by_inv,
                            &property_violation_counts,
                        ),
                    );
                }
            };
            if let Err(error) = unjudged.judge(spec, &domains, &defs) {
                return CheckResult::PrepareError(error);
            }
            let inserted = if let Some(index) = stored_at {
                Some((index, false))
            } else if within_constraints {
                let canonical = symmetry.canonicalize(&transition.state).into_owned();
                let known_key = emission.as_ref().and_then(|e| e.view_key.clone());
                set_checker_level(depth as i64 + 1);
                let inserted = states.insert(canonical, known_key, &spec.vars, &defs);
                set_checker_level(depth as i64);
                match inserted {
                    Ok(inserted) => Some(inserted),
                    Err(e) => {
                        let (trace, actions) = successor_trace(&states, &parent, &parent_action);
                        let dot = do_export(&states, &parent, Some(current_idx), &all_edges);
                        return CheckResult::SuccessorError(
                            SuccessorCheck::View,
                            e,
                            trace,
                            actions,
                            dot,
                            stats_at_error(
                                stats,
                                kept_diameter,
                                &violation_counts_by_inv,
                                &property_violation_counts,
                            ),
                        );
                    }
                }
            } else {
                if needs_liveness_check {
                    if excluded_successors.len() <= current_idx {
                        excluded_successors.resize_with(current_idx + 1, Vec::new);
                    }
                    excluded_successors[current_idx].push(transition.state.clone());
                    if limits.is_some() {
                        held.add_state(&transition.state);
                    }
                }
                None
            };
            if let Some((succ_idx, is_new)) = inserted {
                if is_new {
                    stats.distinct_states = states.len();
                    parent.push(Some(current_idx));
                    parent_action.push(transition.action.clone());
                    if let (Some(trace), Some(stored)) = (&trace, states.get(succ_idx)) {
                        trace.record(stored, Some(current_idx));
                    }
                    if collect_edges {
                        all_edges.push(Vec::new());
                    }
                }
                if collect_edges {
                    if states
                        .get(succ_idx)
                        .is_some_and(|stored| *stored != transition.state)
                    {
                        renamed_successors.insert(
                            (current_idx, all_edges[current_idx].len()),
                            transition.state.clone(),
                        );
                    }
                    all_edges[current_idx].push((succ_idx, transition.action.clone()));
                }
            }
            if inserted.is_none_or(|(_, is_new)| is_new) {
                if inserted.is_some() {
                    kept_diameter = kept_diameter.max(depth + 1);
                }
                update_checker_stats(EvalCheckerStats {
                    distinct: states.len() as i64,
                    level: depth as i64 + 1,
                    diameter: kept_diameter as i64,
                    queue: queue.len() as i64,
                    duration: run_time,
                    generated: stats.states_generated as i64,
                });
                let stored = inserted
                    .filter(|_| symmetry.is_empty())
                    .and_then(|(index, _)| states.get(index));
                let verdict = emission
                    .and_then(|emission| match emission.outcome {
                        Some(Checked::Invariants(verdict)) => Some(verdict),
                        _ => None,
                    })
                    .unwrap_or_else(|| {
                        invariants.verdict(stored.unwrap_or(&transition.state), false)
                    });
                set_checker_level(depth as i64);
                let error_state = Some(inserted.map_or(current_idx, |(idx, _)| idx));
                if let Some(e) = verdict.error {
                    let (trace, actions) = successor_trace(&states, &parent, &parent_action);
                    let dot = do_export(&states, &parent, error_state, &all_edges);
                    let checked = match inserted {
                        Some(_) => InvariantState::Explored,
                        None => InvariantState::Excluded,
                    };
                    return CheckResult::InvariantError(
                        e,
                        trace,
                        actions,
                        dot,
                        checked,
                        stats_at_error(
                            stats,
                            kept_diameter,
                            &violation_counts_by_inv,
                            &property_violation_counts,
                        ),
                    );
                }
                for violated in verdict.violated {
                    let (trace, actions) = successor_trace(&states, &parent, &parent_action);
                    if !config.continue_on_violation {
                        stats.elapsed_secs = elapsed_secs();
                        stats.max_depth_reached = stats.max_depth_reached.max(kept_diameter);
                        stats.dot_graph = do_export(&states, &parent, error_state, &all_edges);
                        return CheckResult::InvariantViolation(
                            Counterexample {
                                trace,
                                actions,
                                violated_invariant: violated,
                            },
                            stats,
                        );
                    }
                    record_invariant_violation(
                        &mut stats,
                        &mut violation_counts_by_inv,
                        violated,
                        &trace,
                        &actions,
                        max_violation_traces,
                    );
                }
            }
            if let Some(trace) = &trace {
                trace.at_successor(false);
            }
            if !action_properties.checks.is_empty() {
                let violated = violated_as_generated.unwrap_or_else(|| {
                    action_properties.violated(
                        &mut env,
                        &mut successor_env,
                        &primed_vars,
                        &transition.state,
                        &defs,
                        &ctx,
                    )
                });
                match violated {
                    Ok(violated) if violated.is_empty() => {}
                    Ok(violated) => {
                        let (trace, actions) = successor_trace(&states, &parent, &parent_action);
                        let mut violations = violated.into_iter().map(|name| PropertyViolation {
                            property: name,
                            kind: PropertyViolationKind::Action,
                            trace: trace.clone(),
                            actions: actions.clone(),
                        });
                        if !config.continue_on_violation
                            && let Some(first) = violations.next()
                        {
                            stats.elapsed_secs = elapsed_secs();
                            record_violation_breakdown(
                                &mut stats,
                                &violation_counts_by_inv,
                                &spec.invariant_names,
                                &property_violation_counts,
                            );
                            stats.max_depth_reached = stats.max_depth_reached.max(kept_diameter);
                            return CheckResult::PropertyViolation(first, stats);
                        }
                        for violation in violations {
                            record_property_violation(
                                &mut stats,
                                &mut property_violation_counts,
                                violation,
                                max_violation_traces,
                            );
                        }
                    }
                    Err(e) => {
                        let (trace, actions) = successor_trace(&states, &parent, &parent_action);
                        let dot = do_export(&states, &parent, Some(current_idx), &all_edges);
                        return CheckResult::SuccessorError(
                            SuccessorCheck::ActionProperty,
                            e,
                            trace,
                            actions,
                            dot,
                            stats_at_error(
                                stats,
                                kept_diameter,
                                &violation_counts_by_inv,
                                &property_violation_counts,
                            ),
                        );
                    }
                }
            }
            if let Some(refinement) = &refinement
                && let Some(from) = states.get(current_idx)
            {
                match refinement.step_refines(from, &transition.state, &spec.vars, &base_env, &defs)
                {
                    Ok(true) => {}
                    Ok(false) => {
                        let (trace, actions) = successor_trace(&states, &parent, &parent_action);
                        stats.elapsed_secs = elapsed_secs();
                        record_violation_breakdown(
                            &mut stats,
                            &violation_counts_by_inv,
                            &spec.invariant_names,
                            &property_violation_counts,
                        );
                        stats.max_depth_reached = stats.max_depth_reached.max(kept_diameter);
                        return CheckResult::RefinementViolation(
                            RefinementViolation {
                                trace,
                                actions,
                                alias: refinement.alias(),
                                at_init: false,
                            },
                            stats,
                        );
                    }
                    Err(e) => {
                        let (trace, actions) = successor_trace(&states, &parent, &parent_action);
                        let dot = do_export(&states, &parent, Some(current_idx), &all_edges);
                        return CheckResult::SuccessorError(
                            SuccessorCheck::Refinement,
                            e,
                            trace,
                            actions,
                            dot,
                            stats_at_error(
                                stats,
                                kept_diameter,
                                &violation_counts_by_inv,
                                &property_violation_counts,
                            ),
                        );
                    }
                }
            }
            if let Some((succ_idx, true)) = inserted {
                queue.push_back((succ_idx, depth + 1));
                stats.states_left_on_queue = queue.len();
            }
        }
        for (position, emission) in emissions {
            let settled = settle_leftover(
                emission,
                |reached| leftover_trace(current_idx, &states, &parent, &parent_action, reached),
                || do_export(&states, &parent, Some(current_idx), &all_edges),
            );
            for leftover in settled {
                let leftover = match leftover {
                    Ok(leftover) => leftover,
                    Err(failed) => {
                        return failed.ending_with(stats_at_error(
                            stats,
                            kept_diameter,
                            &violation_counts_by_inv,
                            &property_violation_counts,
                        ));
                    }
                };
                if config.continue_on_violation {
                    leftover.record(
                        &mut stats,
                        &mut violation_counts_by_inv,
                        &mut property_violation_counts,
                        max_violation_traces,
                    );
                    continue;
                }
                stats.states_generated = generated_before + position + 1;
                stats.elapsed_secs = elapsed_secs();
                stats.max_depth_reached = stats.max_depth_reached.max(kept_diameter);
                return match leftover {
                    Leftover::Invariant(violation) => {
                        stats.dot_graph =
                            do_export(&states, &parent, Some(current_idx), &all_edges);
                        CheckResult::InvariantViolation(violation, stats)
                    }
                    Leftover::Property(violation) => {
                        CheckResult::PropertyViolation(violation, stats)
                    }
                };
            }
        }
        stats.states_generated = generated_before + successors.generated;
        if let Some(e) = next_error {
            let (trace, actions) = reconstruct_trace(current_idx, &states, &parent, &parent_action);
            let dot = do_export(&states, &parent, Some(current_idx), &all_edges);
            return CheckResult::NextError(
                e,
                trace,
                actions,
                dot,
                stats_at_error(
                    stats,
                    kept_diameter,
                    &violation_counts_by_inv,
                    &property_violation_counts,
                ),
            );
        }
        if keeps_registers {
            registers.note(current_idx, read_registers.among(crate::eval::registers()));
        }
    }

    stats.elapsed_secs = elapsed_secs();
    stats.dot_graph = do_export(&states, &parent, None, &all_edges);

    record_violation_breakdown(
        &mut stats,
        &violation_counts_by_inv,
        &spec.invariant_names,
        &property_violation_counts,
    );
    stats.properties_checked = properties_checked(spec, config, &stats);

    if needs_liveness_check {
        if !config.quiet {
            eprintln!("  Running liveness checking...");
        }
        let changes_the_graph = config.view.is_some()
            && symmetry.is_empty()
            && (merged_initial || !renamed_successors.is_empty() || states.repeats_a_state());
        if changes_the_graph {
            let mut kept = HeldStates::default();
            kept.measure(&states);
            all_edges.iter().for_each(|steps| kept.add_steps(steps));
            let left_out = excluded_successors.iter().flatten();
            left_out
                .chain(renamed_successors.values())
                .for_each(|state| kept.add_state(state));
            let limits = limits_without_view(config, kept.bytes, states.len());
            let outcome = liveness_without_view(
                spec,
                &domains,
                &defs,
                config,
                limits,
                effects_before,
                elapsed_secs(),
            );
            match outcome {
                Ok(CheckResult::LivenessViolation(violation, _)) => {
                    return CheckResult::LivenessViolation(violation, stats);
                }
                Ok(CheckResult::LivenessError(error, _)) => {
                    return CheckResult::LivenessError(error, stats);
                }
                Ok(CheckResult::MaxTimeExceeded(_)) => {
                    stats.elapsed_secs = elapsed_secs();
                    return CheckResult::MaxTimeExceeded(stats);
                }
                Ok(_) => return CheckResult::Ok(stats),
                Err(reason) => crate::eval::note_for_user(format!(
                    "liveness was checked on the states the VIEW keeps, where a property can be \
                     reported violated when it holds, or hold when it is violated. It could not \
                     be checked on all the states: {reason}"
                )),
            }
        }
        let ctx = LivenessContext {
            spec,
            domains: &domains,
            defs: &defs,
            config,
            excluded_successors: &excluded_successors,
            registers: keeps_registers.then_some(&registers),
            renamed_successors: &renamed_successors,
            tableau_properties: &tableau_properties,
            symmetry: &symmetry,
        };
        match check_liveness_properties(ctx, &states.list(), &parent, &all_edges, &elapsed_secs) {
            Ok(LivenessCheckOutcome::Ok) => {}
            Ok(LivenessCheckOutcome::Violation(violation)) => {
                return CheckResult::LivenessViolation(violation, stats);
            }
            Ok(LivenessCheckOutcome::TimeExceeded) => {
                stats.elapsed_secs = elapsed_secs();
                stats.dot_graph = do_export(&states, &parent, None, &all_edges);
                return CheckResult::MaxTimeExceeded(stats);
            }
            Err(error) => {
                stats.elapsed_secs = elapsed_secs();
                return CheckResult::LivenessError(error, stats);
            }
        }
    }

    CheckResult::Ok(stats)
}

/// The limits of the search over the states that a cfg `VIEW` leaves out, when the first
/// one kept `states` and held `bytes`.
fn limits_without_view(config: &CheckerConfig, bytes: usize, states: usize) -> StateLimits {
    StateLimits {
        states: config
            .max_states
            .unwrap_or_else(|| VIEW_EXPANSION_STATES.max(4 * states)),
        bytes: VIEW_EXPANSION_BYTES.max(4 * bytes),
        reached: Cell::new(None),
    }
}

/// The liveness verdict over every state of `spec` instead of those its cfg `VIEW`
/// keeps, which stand for others whose steps can differ; otherwise why there is none.
/// `effects` is the state of `TLCSet` and `RandomElement` before the first search. An
/// invariant is not checked again, only evaluated when it has an effect of its own.
fn liveness_without_view(
    spec: &Spec,
    domains: &Env,
    defs: &Definitions,
    config: &CheckerConfig,
    limits: StateLimits,
    effects: crate::eval::EffectState,
    elapsed_secs: f64,
) -> Result<CheckResult, String> {
    let always = || Box::new(Expr::Lit(Value::Bool(true)));
    let effects_of_invariants = (spec.invariants.iter())
        .filter(|invariant| evaluation_is_observable(invariant, defs))
        .map(|invariant| Expr::Or(Box::new(invariant.clone()), always()))
        .collect();
    let spec = Spec {
        invariants: effects_of_invariants,
        invariant_names: Vec::new(),
        safety_properties: Vec::new(),
        ..spec.clone()
    };
    let config = CheckerConfig {
        view: None,
        max_states: Some(limits.states),
        max_seconds: config
            .max_seconds
            .map(|seconds| seconds.saturating_sub(elapsed_secs as u64)),
        allow_deadlock: true,
        quiet: true,
        #[cfg(not(target_arch = "wasm32"))]
        export_dot_path: None,
        #[cfg(not(target_arch = "wasm32"))]
        trace_json_path: None,
        export_dot_string: false,
        count_properties: Vec::new(),
        check_refinement: None,
        ..config.clone()
    };
    let search = || {
        effects.restore();
        check_prepared(
            &spec,
            domains.clone(),
            defs.clone(),
            BTreeMap::new(),
            &config,
            Some(&limits),
        )
    };
    let (result, _) = crate::eval::without_effects(search);
    let failed = |error: String| {
        let error = error.lines().next().unwrap_or_default();
        Err(format!("one that it leaves out fails with \"{error}\""))
    };
    match result {
        CheckResult::Ok(_)
        | CheckResult::LivenessViolation(..)
        | CheckResult::LivenessError(..)
        | CheckResult::MaxTimeExceeded(_) => Ok(result),
        CheckResult::MaxStatesExceeded { .. } => Err(match limits.reached.get() {
            Some(ReachedLimit::Bytes) => format!(
                "their values take more than {} MB",
                limits.bytes / 1_000_000
            ),
            _ => format!("there are more than {} states", limits.states),
        }),
        CheckResult::MaxDepthExceeded { limit, .. } => {
            Err(format!("there are states deeper than {limit}"))
        }
        CheckResult::InitError(error, _)
        | CheckResult::NextError(error, ..)
        | CheckResult::SuccessorError(_, error, ..)
        | CheckResult::InvariantError(error, ..) => failed(error.to_string()),
        _ => Err("they could not all be explored".to_string()),
    }
}

fn record_invariant_violation(
    stats: &mut CheckStats,
    counts: &mut [usize],
    violated: usize,
    trace: &[State],
    actions: &[Option<Arc<str>>],
    max_traces: usize,
) {
    counts[violated] += 1;
    stats.violation_count += 1;
    if stats.violation_traces.len() < max_traces {
        stats.violation_traces.push(Counterexample {
            trace: trace.to_vec(),
            actions: actions.to_vec(),
            violated_invariant: violated,
        });
    }
}

struct ActionPropertyCheck {
    name: Arc<str>,
    action: Rc<Expr>,
    subscript: Rc<Expr>,
}

/// Instantiate each `\A x \in S` around a `[][A]_v` property into concrete
/// action/subscript pairs, so a subscript may depend on the bound variable.
fn expand_action_property(
    name: &Arc<str>,
    formula: &Expr,
    origin: Origin,
    vars: &[Arc<str>],
    domains: &Env,
    defs: &Definitions,
    out: &mut Vec<ActionPropertyCheck>,
) -> Result<(), EvalError> {
    match formula {
        Expr::Forall(var, domain, body) => {
            for element in quantifier_elements(domain, vars, domains, defs)? {
                let concrete = crate::ast::with_value(var, element, body);
                expand_action_property(name, &concrete, Origin::Copied, vars, domains, defs, out)?;
            }
            Ok(())
        }
        Expr::BoxAction(action, subscript) => {
            out.push(ActionPropertyCheck {
                name: name.clone(),
                action: crate::eval::kept_for_run((**action).clone(), origin),
                subscript: crate::eval::kept_for_run((**subscript).clone(), origin),
            });
            Ok(())
        }
        other => Err(EvalError::domain_error(format!(
            "internal: PROPERTY '{name}' has an action part that is not [][A]_v: {other:?}"
        ))),
    }
}

/// The `[][A]_v` properties of a run. When what one of them reads can change within a step
/// (`vary`), they are checked on each successor as it is generated and in TLC's order.
struct ActionProperties {
    checks: Vec<ActionPropertyCheck>,
    vary: bool,
    continue_on_violation: bool,
}

impl ActionProperties {
    fn new(
        checks: Vec<ActionPropertyCheck>,
        defs: &Definitions,
        continue_on_violation: bool,
    ) -> Self {
        let vary = checks
            .iter()
            .flat_map(|property| [&property.action, &property.subscript])
            .any(|part| crate::eval::varies_within_step(part, defs));
        Self {
            checks,
            vary,
            continue_on_violation,
        }
    }

    /// The properties the transition breaks: an `A`-step is required only when the
    /// transition changes `v`. `env` holds the current state (`ctx`) and gets the successor
    /// bound to the primed names; `successor_env` holds the successor alone.
    ///
    /// TLC evaluates `A` first, also for a step that does not change `v`, and nothing after
    /// the first violation. That is only done here when the properties vary within a step,
    /// where `A` can set a register. An error in `v` counts only when `A` is FALSE, and one in
    /// a property after a violated one only with `--continue`.
    fn violated(
        &self,
        env: &mut Env,
        successor_env: &mut Env,
        primed_vars: &[Arc<str>],
        successor: &State,
        defs: &Definitions,
        ctx: &EvalContext,
    ) -> Result<Vec<Arc<str>>, EvalError> {
        bind_state(env, primed_vars, successor);
        bind_state(successor_env, &ctx.state_vars, successor);
        let mut violated = Vec::new();
        for ActionPropertyCheck {
            name,
            action,
            subscript,
        } in &self.checks
        {
            let mut is_unchanged = |env: &mut Env| -> Result<bool, EvalError> {
                let before = eval(subscript, env, defs)?;
                let after =
                    crate::eval::after_step_from(env, || eval(subscript, successor_env, defs))?;
                crate::eval::values_equal(&before, &after)
            };
            if !self.vary && matches!(is_unchanged(env), Ok(true)) {
                continue;
            }
            let holds = match eval_with_context(action, env, defs, ctx) {
                Ok(Value::Bool(true)) => Ok(true),
                Ok(Value::Bool(false)) => is_unchanged(env),
                Ok(other) => Err(EvalError::type_mismatch_ctx("Bool", other, "PROPERTY")),
                Err(error) => Err(error),
            };
            match holds {
                Ok(true) => {}
                Ok(false) => {
                    violated.push(name.clone());
                    if self.vary && !self.continue_on_violation {
                        break;
                    }
                }
                Err(_) if !violated.is_empty() && !self.continue_on_violation => break,
                Err(error) => return Err(error),
            }
        }
        Ok(violated)
    }
}

/// The first of the `properties` on the initial states that `state` does not satisfy.
fn violated_init_property(
    properties: &[(&Arc<str>, &Expr)],
    spec: &Spec,
    state: &State,
    base_env: &Env,
    defs: &Definitions,
) -> Result<Vec<Arc<str>>, EvalError> {
    if properties.is_empty() {
        return Ok(Vec::new());
    }
    let mut env = base_env.clone();
    bind_state(&mut env, &spec.vars, state);
    let ctx = EvalContext {
        state_vars: spec.vars.clone(),
    };
    for (name, predicate) in properties {
        match eval_with_context(predicate, &mut env, defs, &ctx)? {
            Value::Bool(true) => {}
            Value::Bool(false) => return Ok(vec![(*name).clone()]),
            other => return Err(EvalError::type_mismatch_ctx("Bool", other, "PROPERTY")),
        }
    }
    Ok(Vec::new())
}

/// The names of the properties that one state or step violates.
type PropertyVerdict = Result<Vec<Arc<str>>, EvalError>;

/// What checking one state as it was generated found: whether it is within the
/// constraints, its `VIEW` value, and either its invariants' verdict, when it was checked
/// (a new state, or one outside the constraints), or the error of the constraint or
/// `VIEW` that ended generation. `violated_properties` is there when the properties were
/// asked about it too.
struct Emission {
    transition: Transition,
    within: bool,
    view_key: Option<Value>,
    outcome: Option<Checked>,
    violated_properties: Option<PropertyVerdict>,
}

/// What checking the states of one step of the search as they were generated found.
#[derive(Default)]
struct GeneratedStates {
    count: Cell<usize>,
    /// The new states, told apart by their `VIEW` value or, without a `VIEW`, themselves.
    new_views: RefCell<HashSet<Value, HashesValues>>,
    new_states: RefCell<HashSet<State, HashesValues>>,
    /// By the position each was generated at.
    emissions: RefCell<BTreeMap<usize, Emission>>,
    /// The ones [`GeneratedStates::is_first_within`] found within the constraints.
    within: RefCell<HashSet<Transition, HashesValues>>,
}

impl GeneratedStates {
    fn new_count(&self) -> usize {
        self.new_views.borrow().len() + self.new_states.borrow().len()
    }

    /// Whether `transition`, checked last, is within the constraints and none of its copies
    /// checked before it was.
    fn is_first_within(&self, transition: &Transition) -> bool {
        let is_within = self
            .emissions
            .borrow()
            .last_key_value()
            .is_some_and(|(_, last)| last.within);
        is_within && self.within.borrow_mut().insert(transition.clone())
    }

    fn forget_last(&self) {
        self.emissions.borrow_mut().pop_last();
    }

    fn into_emissions(self) -> BTreeMap<usize, Emission> {
        self.emissions.into_inner()
    }
}

/// Whether a state is within the constraints, or the error of the one that failed.
type WithinConstraints = Result<bool, (SuccessorCheck, EvalError)>;

/// Checks each state as it is generated, in TLC's order: the constraints, the `VIEW`,
/// the invariants when it is new or outside the constraints, and the properties, on an
/// initial state only when its invariants were checked.
struct GeneratedChecks<'a> {
    spec: &'a Spec,
    config: &'a CheckerConfig,
    defs: &'a Definitions,
    invariants: &'a Invariants<'a>,
    symmetry: &'a SymmetryConfig,
    states: &'a FoundStates<'a>,
    /// The level of the generated states, 1 for the initial ones.
    level: usize,
    kept_diameter: usize,
    queued: usize,
    generated_before: usize,
    run_time: RunTime,
    is_within: &'a dyn Fn(&Transition) -> WithinConstraints,
    /// Given when what a property reads can change from one state to the next.
    violated_properties: Option<&'a dyn Fn(&Transition) -> PropertyVerdict>,
    found: GeneratedStates,
}

impl GeneratedChecks<'_> {
    /// Checks and records `transition`: whether the search ends with it.
    fn check(&self, transition: &Transition) -> bool {
        let position = self.found.count.replace(self.found.count.get() + 1);
        self.set_stats(position, 0);
        let within = (self.is_within)(transition);
        let (within, view_key, outcome) = self.judge(&transition.state, within, position);
        set_checker_level(self.level as i64 - 1);
        let stops = match &outcome {
            None => false,
            Some(Checked::Invariants(Verdict { violated, error })) => {
                error.is_some() || (!violated.is_empty() && !self.config.continue_on_violation)
            }
            Some(Checked::Failed(..)) => true,
        };
        let is_initial = self.level == 1;
        let is_new = within && outcome.is_some();
        let violated_properties = self
            .violated_properties
            .filter(|_| !stops && (!is_initial || outcome.is_some()))
            .map(|violated_properties| {
                self.set_stats(position, usize::from(is_new && !is_initial));
                let violated = violated_properties(transition);
                self.set_stats(position, 0);
                set_checker_level(self.level as i64 - 1);
                violated
            });
        let stops = stops
            || violated_properties.as_ref().is_some_and(|verdict| {
                verdict.as_ref().map_or(true, |violated| {
                    !violated.is_empty() && (is_initial || !self.config.continue_on_violation)
                })
            });
        if !(is_initial && outcome.is_none() && self.is_stored_as_generated(transition, &view_key))
        {
            self.found.emissions.borrow_mut().insert(
                position,
                Emission {
                    transition: transition.clone(),
                    within,
                    view_key,
                    outcome,
                    violated_properties,
                },
            );
        }
        stops
    }

    /// Whether the state that `transition` repeats is stored as the same state, with neither
    /// a `VIEW` nor a renaming between them.
    fn is_stored_as_generated(&self, transition: &Transition, view_key: &Option<Value>) -> bool {
        view_key.is_none() && *self.symmetry.canonicalize(&transition.state) == transition.state
    }

    fn judge(
        &self,
        state: &State,
        within: WithinConstraints,
        position: usize,
    ) -> (bool, Option<Value>, Option<Checked>) {
        let within = match within {
            Ok(within) => within,
            Err((check, e)) => return (false, None, Some(Checked::Failed(check, e))),
        };
        let mut view_key = None;
        if within {
            let canonical = self.symmetry.canonicalize(state).into_owned();
            set_checker_level(self.level as i64);
            view_key = match self
                .states
                .view_value(&canonical, &self.spec.vars, self.defs)
            {
                Ok(key) => key,
                Err(e) => {
                    let failed = Checked::Failed(SuccessorCheck::View, e);
                    return (within, None, Some(failed));
                }
            };
            let is_new = !self.states.contains(&canonical, view_key.as_ref())
                && match &view_key {
                    Some(key) => self.found.new_views.borrow_mut().insert(key.clone()),
                    None => self.found.new_states.borrow_mut().insert(canonical),
                };
            if !is_new {
                return (within, view_key, None);
            }
        }
        let unqueued = usize::from(within && self.level > 1);
        self.set_stats(position, unqueued);
        let checks_all = self.level == 1 && self.config.continue_on_violation;
        let verdict = self.invariants.verdict(state, checks_all);
        self.set_stats(position, 0);
        (within, view_key, Some(Checked::Invariants(verdict)))
    }

    /// Gives `TLCGet` the statistics at the state generated at `position`, when
    /// `unqueued` of the new ones are not on the queue yet: TLC queues a successor after
    /// its invariants and properties, and an initial state before them.
    fn set_stats(&self, position: usize, unqueued: usize) {
        let new = self.found.new_count();
        let generated = self.generated_before + position + 1;
        if self.level == 1 {
            set_initial_states(generated);
        }
        update_checker_stats(EvalCheckerStats {
            distinct: (self.states.len() + new) as i64,
            level: self.level as i64,
            diameter: match new {
                0 => self.kept_diameter,
                _ => self.kept_diameter.max(self.level),
            } as i64,
            queue: (self.queued + new - unqueued) as i64,
            duration: self.run_time,
            generated: generated as i64,
        });
    }
}

/// The successors to explore when the `VIEW`, a constraint or a property depends on the
/// run, and so can answer differently for two equal ones: each once for every answer of the
/// constraints and the `VIEW`.
fn successors_by_answer(emissions: &BTreeMap<usize, Emission>, generated: usize) -> Successors {
    let mut answers = HashSet::with_capacity(emissions.len());
    let (first_generated_at, transitions) = emissions
        .iter()
        .filter(|(_, emission)| {
            answers.insert((&emission.transition, emission.within, &emission.view_key))
        })
        .map(|(position, emission)| (*position, emission.transition.clone()))
        .unzip();
    Successors {
        transitions,
        first_generated_at,
        generated,
    }
}

/// A trace: its states and the action of each step.
type Steps = (Vec<State>, Vec<Option<Arc<str>>>);

enum Checked {
    Invariants(Verdict),
    Failed(SuccessorCheck, EvalError),
}

/// What a successor the BFS loop dropped as a repeat violates.
enum Leftover {
    Invariant(Counterexample),
    Property(PropertyViolation),
}

impl Leftover {
    fn record(
        self,
        stats: &mut CheckStats,
        invariant_counts: &mut [usize],
        property_counts: &mut BTreeMap<Arc<str>, usize>,
        max_traces: usize,
    ) {
        match self {
            Leftover::Invariant(violation) => record_invariant_violation(
                stats,
                invariant_counts,
                violation.violated_invariant,
                &violation.trace,
                &violation.actions,
                max_traces,
            ),
            Leftover::Property(violation) => {
                record_property_violation(stats, property_counts, violation, max_traces)
            }
        }
    }
}

/// The error of a check on a successor the BFS loop dropped as a repeat.
struct FailedLeftover {
    check: FailedCheck,
    error: EvalError,
    steps: Steps,
    dot: Option<String>,
}

enum FailedCheck {
    Invariant(InvariantState),
    Successor(SuccessorCheck),
}

impl FailedLeftover {
    fn ending_with(self, stats: CheckStats) -> CheckResult {
        let (trace, actions) = self.steps;
        match self.check {
            FailedCheck::Invariant(checked) => {
                CheckResult::InvariantError(self.error, trace, actions, self.dot, checked, stats)
            }
            FailedCheck::Successor(check) => {
                CheckResult::SuccessorError(check, self.error, trace, actions, self.dot, stats)
            }
        }
    }
}

/// What a successor the BFS loop dropped as a repeat still reports, in the order it was
/// checked: what it violates, and the error of its `CONSTRAINT`, `VIEW`, invariants or
/// properties.
fn settle_leftover(
    emission: Emission,
    trace: impl Fn(Transition) -> Steps,
    dot: impl Fn() -> Option<String>,
) -> Vec<Result<Leftover, FailedLeftover>> {
    let (invariants, failed) = match emission.outcome {
        None => (Vec::new(), None),
        Some(Checked::Invariants(Verdict { violated, error })) => {
            let checked = match emission.within {
                true => InvariantState::Explored,
                false => InvariantState::Excluded,
            };
            (
                violated,
                error.map(|e| (FailedCheck::Invariant(checked), e)),
            )
        }
        Some(Checked::Failed(check, e)) => (Vec::new(), Some((FailedCheck::Successor(check), e))),
    };
    let (properties, failed) = match emission.violated_properties {
        None => (Vec::new(), failed),
        Some(Ok(violated)) => (violated, failed),
        Some(Err(e)) => (
            Vec::new(),
            Some((FailedCheck::Successor(SuccessorCheck::ActionProperty), e)),
        ),
    };
    if invariants.is_empty() && properties.is_empty() && failed.is_none() {
        return Vec::new();
    }
    let (trace, actions) = trace(emission.transition);
    let invariants = invariants.into_iter().map(|violated_invariant| {
        Leftover::Invariant(Counterexample {
            trace: trace.clone(),
            actions: actions.clone(),
            violated_invariant,
        })
    });
    let properties = properties.into_iter().map(|property| {
        Leftover::Property(PropertyViolation {
            property,
            kind: PropertyViolationKind::Action,
            trace: trace.clone(),
            actions: actions.clone(),
        })
    });
    let failed = failed.map(|(check, error)| FailedLeftover {
        check,
        error,
        steps: (trace.clone(), actions.clone()),
        dot: dot(),
    });
    invariants
        .chain(properties)
        .map(Ok)
        .chain(failed.map(Err))
        .collect()
}

/// Whether the transition to `successor` satisfies every `ACTION_CONSTRAINT`;
/// `env` holds the current state and gets the successor bound to the primed names.
fn passes_action_constraints(
    constraints: &[Expr],
    unjudged: &UnjudgedConstraints<'_>,
    env: &mut Env,
    primed_vars: &[Arc<str>],
    successor: &State,
    defs: &Definitions,
    ctx: &EvalContext,
) -> Result<bool, EvalError> {
    if constraints.is_empty() {
        return Ok(true);
    }
    bind_state(env, primed_vars, successor);
    let first_index = unjudged.constraints.len().saturating_sub(constraints.len());
    for (index, constraint) in constraints.iter().enumerate() {
        match eval_with_context(constraint, env, defs, ctx)? {
            Value::Bool(true) => {}
            Value::Bool(false) => {
                unjudged.note_false(first_index + index);
                return Ok(false);
            }
            other => {
                return Err(EvalError::type_mismatch_ctx(
                    "Bool",
                    other,
                    "ACTION_CONSTRAINT",
                ));
            }
        }
    }
    Ok(true)
}

/// The sets a cfg `SYMMETRY name` makes symmetric, following TLC, which evaluates
/// the definition to a set of permutations. `Permutations(S)` contributes `S`
/// without enumerating its functions, through unions, zero-parameter definitions
/// (each followed once), `LET`s and inlined operator calls, and the taken branch
/// of an `IF` on a constant condition; any other part is evaluated, and every
/// domain on which it holds all the permutations contributes that domain. As in
/// TLC, a part certain to read a state variable, a part that does not evaluate to
/// a set of functions, a value that is not a function on model values, a
/// definition that is an empty set (not a union), one whose value TLC does not
/// enumerate and one that is a `LET` are errors ([`tlc_set_form`]). A definition
/// whose operator has at least as many arguments as its value has permutations,
/// counting the `arguments` of that operator as written, is not applied, as in
/// TLC, and so is one whose value tla-rs cannot tell TLC enumerates: not applying
/// a symmetry only explores more states. A permutation that completes no set (a
/// single swap, say) is not applied either, with a warning: TLC would apply the
/// group it generates.
fn symmetry_of_definition(
    name: &Arc<str>,
    definition: &Expr,
    arguments: Option<usize>,
    scope: &TlcScope,
    vars: &[Arc<str>],
    quiet: bool,
) -> Result<Option<Vec<BTreeSet<Value>>>, PrepareSpecError> {
    let invalid = |reason: String| PrepareSpecError::InvalidSymmetry(name.clone(), reason);
    if !matches!(definition, Expr::Union(..)) && is_empty_set_literal(definition) {
        return Err(invalid("it holds no permutation".to_string()));
    }
    let TlcScope {
        constants, defs, ..
    } = *scope;
    let form = TlcShapes::default().form(definition, scope);
    if form == TlcSet::Unenumerated {
        return Err(invalid(
            "it must be a set of functions TLC enumerates, but it is built from a function set `[S -> T]` or a `SUBSET`, which TLC does not enumerate".to_string(),
        ));
    }
    if form == TlcSet::Circular {
        if !quiet {
            eprintln!(
                "  Warning: SYMMETRY '{name}' is not applied: its definition reaches an instance operator that is defined by itself, which has no value"
            );
        }
        return Ok(None);
    }
    let mut permuted: BTreeSet<BTreeSet<Value>> = BTreeSet::new();
    let mut functions: BTreeSet<Value> = BTreeSet::new();
    let mut followed: Vec<Arc<str>> = Vec::new();
    let mut operands = vec![definition.clone()];
    while let Some(operand) = operands.pop() {
        let evaluate = |part: &Expr| evaluated_symmetry_part(part, constants, defs, vars);
        match operand {
            Expr::Union(left, right) => operands.extend([*left, *right]),
            Expr::Var(ref other) => match defs.get(other) {
                Some((params, body)) if params.is_empty() => {
                    if !followed.contains(other) {
                        followed.push(other.clone());
                        operands.push(body.as_ref().clone());
                    }
                }
                _ => functions.extend(evaluate(&operand).map_err(invalid)?),
            },
            Expr::Let(ref bound, ref binding, ref body)
                if !matches!(**binding, Expr::Lambda(..)) =>
            {
                operands.push(crate::substitution::substitute_expr(
                    body,
                    &[(bound.clone(), binding.as_ref().clone())],
                ))
            }
            Expr::Permutations(ref set) => match eval(set, &mut constants.clone(), defs) {
                Ok(Value::Set(elements)) => {
                    permuted.insert(elements.as_ref().clone());
                }
                _ => functions.extend(evaluate(&operand).map_err(invalid)?),
            },
            Expr::If(ref condition, ref then_branch, ref else_branch) => {
                match eval(condition, &mut constants.clone(), defs) {
                    Ok(Value::Bool(true)) => operands.push(then_branch.as_ref().clone()),
                    Ok(Value::Bool(false)) => operands.push(else_branch.as_ref().clone()),
                    _ => functions.extend(evaluate(&operand).map_err(invalid)?),
                }
            }
            other => functions.extend(evaluate(&other).map_err(invalid)?),
        }
    }
    let maps = functions
        .iter()
        .map(|function| match function.as_function() {
            AsFunction::Listed(map) => Ok(map),
            AsFunction::Unlisted(_) | AsFunction::NotAFunction => {
                Err(invalid(not_a_permutation(&format_value(function))))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    let permutation_count = permuted
        .iter()
        .map(|set| factorial(set.len()))
        .chain(
            maps.iter()
                .filter(|map| !permuted.iter().any(|set| permutes(map, set)))
                .map(|_| 1),
        )
        .fold(0usize, usize::saturating_add);
    let Some(arguments) = arguments else {
        return Err(invalid(
            "its definition must apply an operator, as TLC requires, but it is a LET".to_string(),
        ));
    };
    if let TlcSet::Unknown(reason) = form {
        if !quiet {
            eprintln!(
                "  Warning: SYMMETRY '{name}' is not applied: its value is {reason}, which tla-rs cannot tell TLC enumerates, and TLC refuses a set it does not enumerate"
            );
        }
        return Ok(None);
    }
    match arguments {
        _ if permutation_count == 0 => {
            if !quiet {
                eprintln!("  Warning: SYMMETRY '{name}' is not applied: it holds no permutation");
            }
            return Ok(None);
        }
        arguments if arguments >= permutation_count => {
            if !quiet {
                eprintln!(
                    "  Warning: SYMMETRY '{name}' is not applied: its value holds {permutation_count} permutation(s), no more than the {arguments} argument(s) of its definition's operator, and TLC applies no symmetry then"
                );
            }
            return Ok(None);
        }
        _ => {}
    }
    let non_model: BTreeSet<String> = permuted
        .iter()
        .flatten()
        .chain(
            maps.iter()
                .flat_map(|map| map.iter().flat_map(|(k, v)| [k, v])),
        )
        .filter(|element| !matches!(element, Value::Model(_)))
        .map(format_value)
        .collect();
    if !non_model.is_empty() {
        return Err(PrepareSpecError::NonModelValueSymmetry(
            name.clone(),
            non_model.into_iter().collect(),
        ));
    }
    let mut bijections_by_domain: BTreeMap<BTreeSet<Value>, usize> = BTreeMap::new();
    for map in &maps {
        let domain: BTreeSet<Value> = map.keys().cloned().collect();
        if permutes(map, &domain) {
            *bijections_by_domain.entry(domain).or_default() += 1;
        }
    }
    let sets: Vec<BTreeSet<Value>> = permuted
        .into_iter()
        .chain(
            bijections_by_domain
                .into_iter()
                .filter(|(domain, count)| *count == factorial(domain.len()))
                .map(|(domain, _)| domain),
        )
        .collect();
    let merged = merged_sets(sets.clone());
    let unapplied = maps
        .iter()
        .filter(|map| {
            let domain: BTreeSet<Value> = map.keys().cloned().collect();
            let moved: BTreeSet<&Value> = map
                .iter()
                .filter(|(from, to)| from != to)
                .map(|(from, _)| from)
                .collect();
            !(permutes(map, &domain)
                && merged
                    .iter()
                    .any(|set| moved.iter().all(|element| set.contains(*element))))
        })
        .count();
    if unapplied > 0 && !quiet {
        eprintln!(
            "  Warning: SYMMETRY '{name}': {unapplied} permutation(s) that are not part of all the permutations of a set are not applied"
        );
    }
    Ok((!sets.is_empty()).then_some(sets))
}

fn not_a_permutation(element: &str) -> String {
    format!(
        "its values must be permutations, functions on a set of model values, but it contains {element}"
    )
}

/// The value of a `SYMMETRY` part that is not read structurally: a set of
/// functions, or the reason TLC would refuse it.
fn evaluated_symmetry_part(
    part: &Expr,
    constants: &Env,
    defs: &Definitions,
    vars: &[Arc<str>],
) -> Result<BTreeSet<Value>, String> {
    if names_state_variable_directly(part, vars) {
        return Err(
            "it must be a constant set of permutations, but it reads a state variable".to_string(),
        );
    }
    if let Some(element) = literal_non_function(part) {
        return Err(not_a_permutation(&element));
    }
    match eval(part, &mut constants.clone(), defs) {
        Ok(Value::Set(values)) => match values.iter().find(|value| !value.is_function()) {
            Some(value) => Err(not_a_permutation(&format_value(value))),
            None => Ok(values.as_ref().clone()),
        },
        Ok(other) => Err(format!(
            "it must be a set of permutations, but it is {}",
            format_value(&other)
        )),
        Err(error) => Err(format!(
            "it must be a constant set of permutations, but evaluating it failed: {error}"
        )),
    }
}

/// How TLC holds the set an expression evaluates to: enumerated, which a
/// `SYMMETRY` must be, or left unenumerated, which TLC refuses ("The symmetry
/// operator must specify a set of functions"). `Unknown` names a shape whose form
/// tla-rs cannot tell; `Circular` is an instance operator that reaches itself, which
/// has no value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TlcSet {
    Enumerated,
    Unenumerated,
    Unknown(&'static str),
    Circular,
}

impl TlcSet {
    fn union(self, other: TlcSet) -> TlcSet {
        match (self, other) {
            (TlcSet::Unenumerated, _) | (_, TlcSet::Unenumerated) => TlcSet::Unenumerated,
            (TlcSet::Circular, _) | (_, TlcSet::Circular) => TlcSet::Circular,
            (TlcSet::Enumerated, TlcSet::Enumerated) => TlcSet::Enumerated,
            (TlcSet::Unknown(reason), _) | (_, TlcSet::Unknown(reason)) => TlcSet::Unknown(reason),
        }
    }

    fn intersection(self, other: TlcSet) -> TlcSet {
        match (self, other) {
            (TlcSet::Circular, _) | (_, TlcSet::Circular) => TlcSet::Circular,
            (TlcSet::Enumerated, _) | (_, TlcSet::Enumerated) => TlcSet::Enumerated,
            (TlcSet::Unenumerated, TlcSet::Unenumerated) => TlcSet::Unenumerated,
            (TlcSet::Unknown(reason), _) | (_, TlcSet::Unknown(reason)) => TlcSet::Unknown(reason),
        }
    }

    fn all(forms: impl Iterator<Item = TlcSet>, mixed: &'static str) -> TlcSet {
        forms
            .reduce(|left, right| match (left, right) {
                (TlcSet::Circular, _) | (_, TlcSet::Circular) => TlcSet::Circular,
                (TlcSet::Unknown(reason), _) | (_, TlcSet::Unknown(reason)) => {
                    TlcSet::Unknown(reason)
                }
                (left, right) if left == right => left,
                _ => TlcSet::Unknown(mixed),
            })
            .unwrap_or(TlcSet::Unknown(mixed))
    }
}

/// Where the names of an expression whose form [`TlcShapes::form`] judges are
/// resolved: `constants` holds the constants with their values, `substituted`
/// the constants the cfg replaced by a definition (`P <- Def`), judged by that
/// definition's body. Inside an instance only its own definitions are seen.
struct TlcScope<'a> {
    constants: &'a Env,
    defs: &'a Definitions,
    substituted: &'a BTreeMap<Arc<str>, Arc<str>>,
}

/// The state of one judgment: the definitions of the current module being
/// followed, which make a cycle `Unknown`, the instance operators being followed
/// (`alias!Op`), which make a cycle `Circular`, and the form of each bound name,
/// renamed apart so that no definition or constant can be taken for it.
#[derive(Default)]
struct TlcShapes {
    followed: Vec<Arc<str>>,
    instances: Vec<Arc<str>>,
    bound: Vec<(Arc<str>, TlcSet)>,
}

impl TlcShapes {
    /// The form in which TLC holds the value of a `SYMMETRY` definition `expr`,
    /// judged from its shape. Enumerated: `Permutations`, a set written out, a
    /// set of the form `{e : x \in S}`, a constant given a value, a filter or
    /// difference of an enumerated set, a union of two, an intersection with one,
    /// `UNION` of an enumerated set of enumerated sets, a `CHOOSE` among
    /// enumerated sets or of a subset of an enumerated set, the `DOMAIN` of a
    /// function built over one. Unenumerated: a function set `[S -> T]`, a
    /// `SUBSET`, and what those rules build from them. Definitions, operators (of
    /// an instance too), `LET`s, the taken branch of a constant `IF` or `CASE`, a
    /// tuple's, record's or built function's element, and bound names (a set
    /// map's by the members of its domain, an applied function's by its argument
    /// when the members of its domain have the same form, since TLC binds the one
    /// or the other) are followed; any other shape is `Unknown`.
    fn form(&mut self, expr: &Expr, scope: &TlcScope) -> TlcSet {
        let condition = |test: &Expr| eval(test, &mut scope.constants.clone(), scope.defs).ok();
        match expr {
            Expr::Permutations(_) | Expr::SetEnum(_) | Expr::SetMap(..) => TlcSet::Enumerated,
            Expr::Lit(Value::Set(_)) => TlcSet::Enumerated,
            Expr::FunctionSet(..) | Expr::Powerset(_) => TlcSet::Unenumerated,
            Expr::SetFilter(_, domain, _) | Expr::SetMinus(domain, _) => self.form(domain, scope),
            Expr::Union(left, right) => {
                let left = self.form(left, scope);
                left.union(self.form(right, scope))
            }
            Expr::Intersect(left, right) => {
                let left = self.form(left, scope);
                left.intersection(self.form(right, scope))
            }
            Expr::If(test, then_branch, else_branch) => match condition(test) {
                Some(Value::Bool(true)) => self.form(then_branch, scope),
                Some(Value::Bool(false)) => self.form(else_branch, scope),
                _ => TlcSet::Unknown("an IF whose condition is not constant"),
            },
            Expr::Case(arms) => match arms.iter().find(|(test, _)| {
                matches!(test, Expr::MatchesTuple(..))
                    || matches!(condition(test), Some(Value::Bool(true)))
            }) {
                Some((_, body)) => self.form(body, scope),
                None => TlcSet::Unknown("a CASE with no constant arm that holds"),
            },
            Expr::BigUnion(sets) => match self.form(sets, scope) {
                TlcSet::Enumerated => self.union_member_form(sets, scope),
                other => other,
            },
            Expr::Choose(_, domain, _) => self.member_form(domain, scope),
            Expr::TupleAccess(tuple, position) => match tuple.as_ref() {
                Expr::TupleLit(items) => items
                    .get(*position)
                    .map_or(TlcSet::Unknown("an element of a tuple"), |item| {
                        self.form(item, scope)
                    }),
                Expr::FnDef(bound, _, body) => self.bound_form(
                    bound,
                    TlcSet::Unknown("a function applied to a number"),
                    body,
                    scope,
                ),
                _ => TlcSet::Unknown("an element of a tuple or function"),
            },
            Expr::FnApp(function, argument) => match function.as_ref() {
                Expr::FnDef(bound, domain, body) => {
                    let argument = self.form(argument, scope);
                    let member = self.member_form(domain, scope);
                    let bound_to = match (argument, member) {
                        (TlcSet::Circular, _) | (_, TlcSet::Circular) => TlcSet::Circular,
                        (left, right) if left == right && !matches!(left, TlcSet::Unknown(_)) => {
                            left
                        }
                        _ => TlcSet::Unknown(
                            "a built function applied to an argument, whose name TLC binds to the argument or to a member of the domain",
                        ),
                    };
                    self.bound_form(bound, bound_to, body, scope)
                }
                _ => TlcSet::Unknown("a function application"),
            },
            Expr::RecordAccess(record, field) => match record.as_ref() {
                Expr::RecordLit(fields) => fields
                    .iter()
                    .find(|(name, _)| name == field)
                    .map_or(TlcSet::Unknown("a field of a record"), |(_, value)| {
                        self.form(value, scope)
                    }),
                _ => TlcSet::Unknown("a field of a record"),
            },
            Expr::Domain(function) => match function.as_ref() {
                Expr::FnDef(_, domain, _) => self.form(domain, scope),
                _ => TlcSet::Unknown("the DOMAIN of a function"),
            },
            Expr::Let(bound, binding, body) if !matches!(**binding, Expr::Lambda(..)) => self.form(
                &crate::substitution::substitute_expr(
                    body,
                    &[(bound.clone(), binding.as_ref().clone())],
                ),
                scope,
            ),
            Expr::Var(name) => match self.bound.iter().find(|(bound, _)| bound == name) {
                Some((_, form)) => *form,
                None => self.call_form(name, &[], scope),
            },
            Expr::FnCall(name, args) => self.call_form(name, args, scope),
            Expr::CustomOp(name, left, right) => self.call_form(
                name,
                &[left.as_ref().clone(), right.as_ref().clone()],
                scope,
            ),
            Expr::QualifiedCall(instance, operator, args) => {
                self.instance_call_form(instance, operator, args)
            }
            _ => TlcSet::Unknown("computed by an operator whose result TLC may not enumerate"),
        }
    }

    /// The form of `body` with `bound` of the form `form`: the members of a set
    /// map's domain, or the form shared by the argument a built function is applied
    /// to and the members of its domain. `bound` is renamed to a name no definition
    /// or constant has.
    fn bound_form(
        &mut self,
        bound: &Arc<str>,
        form: TlcSet,
        body: &Expr,
        scope: &TlcScope,
    ) -> TlcSet {
        let renamed: Arc<str> = Arc::from(format!("{bound}\u{0}{}", self.bound.len()));
        self.bound.push((renamed.clone(), form));
        let body =
            crate::substitution::substitute_expr(body, &[(bound.clone(), Expr::Var(renamed))]);
        self.form(&body, scope)
    }

    /// The form of the value of the operator `name` applied to `args`: its body
    /// with the arguments in place of its parameters. A constant given a value is
    /// enumerated; one the cfg replaced by a definition has that definition's form.
    fn call_form(&mut self, name: &Arc<str>, args: &[Expr], scope: &TlcScope) -> TlcSet {
        match scope.defs.get(name) {
            Some(_) if self.followed.contains(name) => TlcSet::Unknown("a recursive definition"),
            Some((params, body)) if params.len() == args.len() => {
                let substitutions: Vec<(Arc<str>, Expr)> =
                    params.iter().cloned().zip(args.iter().cloned()).collect();
                let body = crate::substitution::substitute_expr(body, &substitutions);
                self.followed.push(name.clone());
                let form = self.form(&body, scope);
                self.followed.pop();
                form
            }
            Some(_) => TlcSet::Unknown("an operator applied to a different number of arguments"),
            None if !args.is_empty() => TlcSet::Unknown("an operator tla-rs does not see"),
            None => match scope.substituted.get(name) {
                Some(target) => match scope.defs.get(target) {
                    Some((params, body))
                        if params.is_empty() && !self.followed.contains(target) =>
                    {
                        self.followed.push(target.clone());
                        let form = self.form(body, scope);
                        self.followed.pop();
                        form
                    }
                    _ => TlcSet::Unknown(
                        "a constant replaced by a definition tla-rs does not follow",
                    ),
                },
                None if scope.constants.contains_key(name) => TlcSet::Enumerated,
                None => TlcSet::Unknown("an operator tla-rs does not see"),
            },
        }
    }

    /// The form of `alias!operator(args)`, judged among the instance's own
    /// definitions, its `WITH` substitutions applied: no constant or definition of
    /// the root is seen there.
    fn instance_call_form(
        &mut self,
        instance: &Expr,
        operator: &Arc<str>,
        args: &[Expr],
    ) -> TlcSet {
        let Expr::Var(alias) = instance else {
            return TlcSet::Unknown("an operator of a parameterized instance");
        };
        let Some(defs) = crate::eval::resolved_instance_definitions(alias) else {
            return TlcSet::Unknown("an operator of a parameterized instance");
        };
        let qualified: Arc<str> = Arc::from(format!("{alias}!{operator}"));
        if self.instances.contains(&qualified) {
            return TlcSet::Circular;
        }
        let constants = Env::new();
        let substituted = BTreeMap::new();
        let scope = TlcScope {
            constants: &constants,
            defs: &defs,
            substituted: &substituted,
        };
        self.instances.push(qualified);
        let outer = std::mem::take(&mut self.followed);
        let form = match defs.get(operator) {
            Some(_) => self.call_form(operator, args, &scope),
            None => TlcSet::Unknown("an operator of an instance"),
        };
        self.followed = outer;
        self.instances.pop();
        form
    }

    /// The form of the members of `sets`; members of different forms make it
    /// `Unknown`, since which one is taken depends on the value.
    fn member_form(&mut self, sets: &Expr, scope: &TlcScope) -> TlcSet {
        let mixed = "a member of a set holding sets TLC enumerates and sets it does not";
        match sets {
            Expr::SetEnum(members) => {
                let forms: Vec<TlcSet> = members
                    .iter()
                    .map(|member| self.form(member, scope))
                    .collect();
                TlcSet::all(forms.into_iter(), mixed)
            }
            Expr::Union(left, right) => {
                let forms = [
                    self.member_form(left, scope),
                    self.member_form(right, scope),
                ];
                TlcSet::all(forms.into_iter(), mixed)
            }
            Expr::SetFilter(_, domain, _) | Expr::SetMinus(domain, _) => {
                self.member_form(domain, scope)
            }
            Expr::SetMap(bound, domain, body) => {
                let member = self.member_form(domain, scope);
                self.bound_form(bound, member, body, scope)
            }
            Expr::Powerset(set) if self.form(set, scope) == TlcSet::Enumerated => {
                TlcSet::Enumerated
            }
            _ => TlcSet::Unknown("a member of a set whose members are not written out"),
        }
    }

    /// The form of `UNION sets`, `sets` being enumerated: unenumerated when one of
    /// its members is, as TLC's `UNION` then is.
    fn union_member_form(&mut self, sets: &Expr, scope: &TlcScope) -> TlcSet {
        match sets {
            Expr::SetEnum(members) => members
                .iter()
                .map(|member| self.form(member, scope))
                .collect::<Vec<_>>()
                .into_iter()
                .fold(TlcSet::Enumerated, TlcSet::union),
            Expr::SetFilter(_, domain, _) => self.union_member_form(domain, scope),
            Expr::SetMap(bound, domain, body) => {
                let member = self.member_form(domain, scope);
                self.bound_form(bound, member, body, scope)
            }
            Expr::Lit(Value::Set(_)) => TlcSet::Enumerated,
            _ => TlcSet::Unknown("a UNION of a set whose members are not written out"),
        }
    }
}

/// Whether `map` is a function from `set` onto `set`.
fn permutes(map: &BTreeMap<Value, Value>, set: &BTreeSet<Value>) -> bool {
    map.keys().eq(set.iter()) && map.values().collect::<BTreeSet<_>>() == set.iter().collect()
}

fn factorial(n: usize) -> usize {
    (1..=n).fold(1usize, usize::saturating_mul)
}

/// The first element of a set written out (`{<<a, b>>, 1}`) that is written as a
/// value no permutation can be: a number, string, boolean, tuple, record or set.
fn literal_non_function(part: &Expr) -> Option<String> {
    match part {
        Expr::SetEnum(elements) => elements.iter().find_map(|element| match element {
            Expr::TupleLit(_) => Some("a tuple".to_string()),
            Expr::RecordLit(_) => Some("a record".to_string()),
            Expr::SetEnum(_) => Some("a set".to_string()),
            Expr::Lit(value) if !matches!(value, Value::Fn(_)) => Some(format_value(value)),
            _ => None,
        }),
        Expr::Lit(Value::Set(elements)) => elements
            .iter()
            .find(|element| !matches!(element, Value::Fn(_)))
            .map(format_value),
        _ => None,
    }
}

/// Whether evaluating `part` is certain to read a state variable: the part, or
/// the set a `Permutations` part permutes, is a state variable or a set written
/// out with a state variable as one of its elements.
fn names_state_variable_directly(part: &Expr, vars: &[Arc<str>]) -> bool {
    let is_state_variable = |expr: &Expr| matches!(expr, Expr::Var(name) if vars.contains(name));
    let set_names_state_variable = |set: &Expr| match set {
        Expr::SetEnum(elements) => elements.iter().any(is_state_variable),
        other => is_state_variable(other),
    };
    match part {
        Expr::Permutations(set) => set_names_state_variable(set),
        other => set_names_state_variable(other),
    }
}

fn is_empty_set_literal(part: &Expr) -> bool {
    match part {
        Expr::SetEnum(elements) => elements.is_empty(),
        Expr::Lit(Value::Set(elements)) => elements.is_empty(),
        _ => false,
    }
}

/// `sets` with every two that share an element joined, until none do: the
/// permutations of two such sets together permute their union in every way, and
/// a set given twice is one set.
fn merged_sets(sets: Vec<BTreeSet<Value>>) -> Vec<BTreeSet<Value>> {
    sets.into_iter().fold(Vec::new(), |merged, set| {
        let (overlapping, mut disjoint): (Vec<_>, Vec<_>) = merged
            .into_iter()
            .partition(|other: &BTreeSet<Value>| !other.is_disjoint(&set));
        disjoint.push(overlapping.into_iter().flatten().chain(set).collect());
        disjoint
    })
}

fn record_violation_breakdown(
    stats: &mut CheckStats,
    counts_by_invariant: &[usize],
    invariant_names: &[Option<Arc<str>>],
    counts_by_property: &BTreeMap<Arc<str>, usize>,
) {
    stats.violations_by_invariant = counts_by_invariant
        .iter()
        .enumerate()
        .filter(|(_, count)| **count > 0)
        .map(|(index, count)| (invariant_names.get(index).cloned().flatten(), *count))
        .collect();
    stats.violations_by_property = counts_by_property
        .iter()
        .map(|(name, count)| (name.clone(), *count))
        .collect();
}

fn record_property_violation(
    stats: &mut CheckStats,
    counts: &mut BTreeMap<Arc<str>, usize>,
    violation: PropertyViolation,
    max_traces: usize,
) {
    *counts.entry(violation.property.clone()).or_default() += 1;
    stats.violation_count += 1;
    if stats.property_violation_traces.len() < max_traces {
        stats.property_violation_traces.push(violation);
    }
}

/// The cfg `PROPERTY` names whose every part was checked without a recorded
/// violation, plus the `*Spec` definitions whose temporal conjuncts were checked in
/// the legacy mode.
fn properties_checked(spec: &Spec, config: &CheckerConfig, stats: &CheckStats) -> Vec<Arc<str>> {
    let has_liveness = |name: &Arc<str>| spec.liveness_properties.iter().any(|p| &p.name == name);
    let violated = |name: &Arc<str>| {
        stats
            .violations_by_invariant
            .iter()
            .any(|(n, _)| n.as_ref() == Some(name))
            || stats.violations_by_property.iter().any(|(n, _)| n == name)
    };
    let mut names: Vec<Arc<str>> = config
        .properties
        .iter()
        .filter(|name| (config.check_liveness || !has_liveness(name)) && !violated(name))
        .cloned()
        .collect();
    if config.check_liveness {
        for property in spec
            .liveness_properties
            .iter()
            .filter(|p| p.from_specification)
        {
            if !names.contains(&property.name) {
                names.push(property.name.clone());
            }
        }
    }
    names
}

enum LivenessCheckOutcome {
    Ok,
    Violation(LivenessViolation),
    TimeExceeded,
}

struct LivenessContext<'a> {
    spec: &'a Spec,
    domains: &'a Env,
    defs: &'a Definitions,
    config: &'a CheckerConfig,
    excluded_successors: &'a [Vec<State>],
    registers: Option<&'a RegisterHistory>,
    renamed_successors: &'a HashMap<(usize, usize), State>,
    tableau_properties: &'a [TableauProperty],
    symmetry: &'a SymmetryConfig,
}

/// The graph a symmetry-reduced search explored: representative states, their
/// parents, the steps recorded from each, the states those steps actually reached
/// where symmetry renamed them, and the successors outside the `CONSTRAINT`.
#[derive(Clone, Copy)]
struct ReducedGraph<'a> {
    states: &'a [&'a State],
    parent: &'a [Option<usize>],
    all_edges: &'a [EdgeList],
    renamed_successors: &'a HashMap<(usize, usize), State>,
    excluded_successors: &'a [Vec<State>],
    registers: Option<&'a RegisterHistory>,
}

/// Why liveness under `SYMMETRY` cannot run on the expanded graph.
enum ExpansionFailure {
    GroupTooLarge {
        order: Option<usize>,
        representatives: usize,
    },
    GraphTooLarge,
    /// A recorded successor is not a renaming of the representative it was stored
    /// as, so the expansion cannot rename the step.
    NotARenaming,
    /// The time budget ran out while the graph was expanded.
    OutOfTime,
}

/// The state graph a symmetry-reduced search stands for: every renaming of every
/// reachable representative state, reached from the renamed initial states, with
/// each recorded step renamed alongside its source.
struct SymmetryExpansion {
    states: IndexSet<State>,
    parent: Vec<Option<usize>>,
    edges: Vec<EdgeList>,
    excluded: Vec<Vec<State>>,
    sources: RenamedStates,
}

/// Liveness under `SYMMETRY` is checked on the states and steps of the specification
/// itself, not on representatives: a property stated per element of a symmetric set
/// cannot be judged on states that rename the elements, and a counterexample over
/// representatives need not be a behavior. A representative `c` stands for every
/// `ρ(c)`, whose successors are `ρ(t)` for the states `t` its recorded steps reach;
/// a step whose successor was renamed to its representative `r` reached `σ(r)`, so
/// `ρ(c)` steps to `(ρ∘σ)(r)`.
fn expand_by_symmetry(
    symmetry: &SymmetryConfig,
    reduced: &ReducedGraph<'_>,
    limit: usize,
    time_exceeded: &dyn Fn() -> bool,
) -> Result<SymmetryExpansion, ExpansionFailure> {
    use ExpansionFailure::{GraphTooLarge, GroupTooLarge, NotARenaming, OutOfTime};
    let ReducedGraph {
        states,
        parent,
        all_edges,
        renamed_successors,
        excluded_successors,
        registers,
    } = *reduced;
    let reduction = symmetry;
    let held_by_registers = registers.map(RegisterHistory::values).unwrap_or_default();
    let symmetry = &symmetry.restricted_to(
        states
            .iter()
            .copied()
            .chain(excluded_successors.iter().flatten())
            .chain(renamed_successors.values())
            .chain(&held_by_registers),
    );
    let group = symmetry
        .group(limit / states.len().max(1))
        .ok_or(GroupTooLarge {
            order: symmetry.order(),
            representatives: states.len(),
        })?;
    let position: HashMap<&Permutation, usize> =
        group.iter().enumerate().map(|(i, p)| (p, i)).collect();
    let identity = group
        .iter()
        .position(|p| p.iter().all(|(k, v)| k == v))
        .ok_or(NotARenaming)?;
    let mut renaming: HashMap<(usize, usize), usize> = HashMap::new();
    for (&(from, edge), reached) in renamed_successors {
        if time_exceeded() {
            return Err(OutOfTime);
        }
        let target = all_edges
            .get(from)
            .and_then(|edges| edges.get(edge))
            .ok_or(NotARenaming)?
            .0;
        let representative = *states.get(target).ok_or(NotARenaming)?;
        let reached = symmetry.permute(reached, &group[identity]);
        let (_, to_representative) = reduction.canonical_form(&reached);
        let from_representative: Permutation = to_representative
            .iter()
            .map(|(element, place)| (place.clone(), element.clone()))
            .collect();
        let sigma_renaming: Permutation = group[identity]
            .keys()
            .map(|element| {
                let image = from_representative.get(element).unwrap_or(element);
                (element.clone(), image.clone())
            })
            .collect();
        let sigma = position.get(&sigma_renaming).copied().ok_or(NotARenaming)?;
        if symmetry.permute(representative, &group[sigma]) != reached {
            return Err(NotARenaming);
        }
        renaming.insert((from, edge), sigma);
    }
    let compose = |outer: usize, inner: usize| -> Option<usize> {
        let composed: Permutation = group[inner]
            .iter()
            .map(|(x, y)| (x.clone(), group[outer].get(y).unwrap_or(y).clone()))
            .collect();
        position.get(&composed).copied()
    };

    let mut expansion = SymmetryExpansion {
        states: IndexSet::new(),
        parent: Vec::new(),
        edges: Vec::new(),
        excluded: Vec::new(),
        sources: RenamedStates::default(),
    };
    let mut origin: Vec<(usize, usize)> = Vec::new();
    let mut queue = VecDeque::new();
    for (representative, state) in states.iter().enumerate() {
        if parent.get(representative).copied().flatten().is_none() {
            for (rho, permutation) in group.iter().enumerate() {
                add_expanded(
                    &mut expansion,
                    &mut origin,
                    &mut queue,
                    symmetry.permute(state, permutation),
                    None,
                    (representative, rho),
                );
            }
        }
    }
    while let Some(node) = queue.pop_front() {
        if expansion.states.len() > limit {
            return Err(GraphTooLarge);
        }
        if time_exceeded() {
            return Err(OutOfTime);
        }
        let (representative, rho) = origin[node];
        let mut edges = Vec::new();
        for (edge, (target, action)) in all_edges
            .get(representative)
            .ok_or(NotARenaming)?
            .iter()
            .enumerate()
        {
            let sigma = renaming
                .get(&(representative, edge))
                .copied()
                .unwrap_or(identity);
            let permutation = compose(rho, sigma).ok_or(NotARenaming)?;
            let representative_target = *states.get(*target).ok_or(NotARenaming)?;
            let successor = symmetry.permute(representative_target, &group[permutation]);
            let index = add_expanded(
                &mut expansion,
                &mut origin,
                &mut queue,
                successor,
                Some(node),
                (*target, permutation),
            );
            edges.push((index, action.clone()));
        }
        expansion.edges[node] = edges;
        expansion.excluded[node] = excluded_successors
            .get(representative)
            .into_iter()
            .flatten()
            .map(|state| symmetry.permute(state, &group[rho]))
            .collect();
    }
    expansion.sources = RenamedStates {
        origins: origin,
        renamings: group,
    };
    Ok(expansion)
}

/// Adds `state` to the expansion, reached from `from`, as the renaming `source.1` of
/// the representative `source.0`; a new state is queued for its own steps.
fn add_expanded(
    expansion: &mut SymmetryExpansion,
    origin: &mut Vec<(usize, usize)>,
    queue: &mut VecDeque<usize>,
    state: State,
    from: Option<usize>,
    source: (usize, usize),
) -> usize {
    let (index, is_new) = expansion.states.insert_full(state);
    if is_new {
        expansion.parent.push(from);
        expansion.edges.push(Vec::new());
        expansion.excluded.push(Vec::new());
        origin.push(source);
        queue.push_back(index);
    }
    index
}

fn unexpanded_symmetry(
    spec: &Spec,
    reason: &str,
) -> Result<Option<SymmetryExpansion>, LivenessError> {
    match spec.liveness_properties.first() {
        Some(property) => Err(LivenessError::property(&property.name)(
            EvalError::domain_error(format!(
                "liveness under SYMMETRY was not checked: {reason}. On the representative \
                 states alone a property can be reported violated when it holds, or hold when \
                 it is violated, so no verdict is given"
            )),
        )),
        None => Ok(None),
    }
}

fn check_liveness_properties(
    ctx: LivenessContext<'_>,
    states: &[&State],
    parent: &[Option<usize>],
    all_edges: &[EdgeList],
    elapsed_secs: &dyn Fn() -> f64,
) -> Result<LivenessCheckOutcome, LivenessError> {
    let LivenessContext {
        spec,
        domains,
        defs,
        config,
        excluded_successors,
        registers,
        renamed_successors,
        tableau_properties,
        symmetry,
    } = ctx;
    let time_exceeded = || match config.max_seconds {
        Some(max_secs) => elapsed_secs() as u64 >= max_secs,
        None => false,
    };

    let expansion = if symmetry.is_empty() {
        None
    } else if config.view.is_some() {
        unexpanded_symmetry(
            spec,
            "a VIEW is set, and a step the VIEW merges into a state it did not reach is not \
             a renaming, so the graph cannot be expanded by the symmetry group; rerun without \
             SYMMETRY or without the VIEW",
        )?
    } else {
        let reduced = ReducedGraph {
            states,
            parent,
            all_edges,
            renamed_successors,
            excluded_successors,
            registers,
        };
        let limit = config.max_states.unwrap_or(SYMMETRY_EXPANSION_STATES);
        match expand_by_symmetry(symmetry, &reduced, limit, &time_exceeded) {
            Ok(expansion) => Some(expansion),
            Err(ExpansionFailure::OutOfTime) => return Ok(LivenessCheckOutcome::TimeExceeded),
            Err(ExpansionFailure::GroupTooLarge {
                order,
                representatives,
            }) => {
                let permutations =
                    order.map_or_else(|| "too many".to_string(), |order| order.to_string());
                unexpanded_symmetry(
                    spec,
                    &format!(
                        "the symmetry group ({permutations} permutations) times the \
                         {representatives} representative states exceeds the budget of {limit} \
                         states; rerun without SYMMETRY, or with a larger --max-states"
                    ),
                )?
            }
            Err(ExpansionFailure::GraphTooLarge) => unexpanded_symmetry(
                spec,
                &format!(
                    "the graph expanded by the symmetry group exceeds the budget of {limit} \
                     states; rerun without SYMMETRY, or with a larger --max-states"
                ),
            )?,
            Err(ExpansionFailure::NotARenaming) => unexpanded_symmetry(
                spec,
                "a successor reached under SYMMETRY is not a renaming of the representative it \
                 was stored as; rerun without SYMMETRY",
            )?,
        }
    };
    let no_renaming = HashMap::new();
    let expanded_states: Vec<&State> = expansion
        .iter()
        .flat_map(|expanded| &expanded.states)
        .collect();
    let (states, parent, all_edges, renamed_successors, excluded_successors, renamed) =
        match &expansion {
            Some(expanded) => (
                &expanded_states[..],
                &expanded.parent[..],
                &expanded.edges[..],
                &no_renaming,
                &expanded.excluded[..],
                Some(&expanded.sources),
            ),
            None => (
                states,
                parent,
                all_edges,
                renamed_successors,
                excluded_successors,
                None,
            ),
        };

    let mut graph = StateGraph::new();

    for (&state, &found_from) in states.iter().zip(parent) {
        graph.add_state(state.clone(), found_from);
    }

    if !config.quiet {
        eprintln!(
            "  Reusing {} collected forward edge lists...",
            all_edges.len()
        );
    }

    for (state_idx, edges) in all_edges.iter().enumerate() {
        if time_exceeded() {
            return Ok(LivenessCheckOutcome::TimeExceeded);
        }

        for (position, (succ_idx, action)) in edges.iter().enumerate() {
            match renamed_successors.get(&(state_idx, position)) {
                Some(reached) => {
                    graph.add_renamed_edge(state_idx, *succ_idx, action.clone(), reached.clone())
                }
                None => graph.add_edge(state_idx, *succ_idx, action.clone()),
            }
        }
    }

    if time_exceeded() {
        return Ok(LivenessCheckOutcome::TimeExceeded);
    }

    let stutter_targets: Vec<usize> = (0..graph.state_count())
        .filter(|&idx| {
            !graph
                .successors(idx)
                .iter()
                .any(|e| e.target == idx && e.renamed.is_none())
        })
        .collect();
    for idx in stutter_targets {
        graph.add_edge(idx, idx, None);
    }

    let fairness = behavior_assumptions(spec, domains, defs)
        .map_err(LivenessError::fairness)?
        .fairness;
    let fairness_context = liveness::FairnessContext {
        excluded: excluded_successors,
        vars: &spec.vars,
        constants: domains,
        defs,
        next: spec.next.as_ref(),
        registers: registers.map(|history| StateRegisters { history, renamed }),
    };
    if config.liveness_engine == LivenessEngine::Tableau {
        let table = liveness::FairnessTable::build(&graph, &fairness, &fairness_context)
            .map_err(LivenessError::fairness)?;
        return tableau_liveness(
            spec,
            domains,
            defs,
            tableau_properties,
            &graph,
            &table,
            &time_exceeded,
        );
    }
    let mut liveness_properties = Vec::new();
    for property in &spec.liveness_properties {
        expand_liveness(
            &property.name,
            &property.formula,
            &spec.vars,
            domains,
            defs,
            &mut liveness_properties,
        )
        .map_err(LivenessError::property(&property.name))?;
    }
    let table = liveness::FairnessTable::build(&graph, &fairness, &fairness_context)
        .map_err(LivenessError::fairness)?;

    for (name, property) in &liveness_properties {
        if time_exceeded() {
            return Ok(LivenessCheckOutcome::TimeExceeded);
        }
        if let Some(lasso) =
            liveness::find_violation(&graph, &table, property, &spec.vars, domains, defs)
                .map_err(LivenessError::property(name))?
        {
            let states_at = |indices: &[usize]| -> Vec<State> {
                indices
                    .iter()
                    .filter_map(|&idx| graph.get_state(idx).cloned())
                    .collect()
            };
            let violation = LivenessViolation {
                prefix: states_at(&lasso.prefix),
                cycle: states_at(&lasso.cycle),
                property: name.to_string(),
                fairness_info: table.fairness_info(&graph, &lasso.cycle),
            };
            return Ok(LivenessCheckOutcome::Violation(violation));
        }
    }

    Ok(LivenessCheckOutcome::Ok)
}

/// A liveness property as the tableau checker searches it: the negation of the
/// property conjoined with the specification's temporal assumptions, compiled.
struct TableauProperty {
    name: Arc<str>,
    violation: crate::ltl_check::Compiled,
    atoms: crate::ltl::AtomTable,
}

/// Whether the temporal assumptions the fairness conditions leave over are formulas
/// tla-rs can translate, as the tableau engine finds when it applies them. The legacy
/// engine only warns that it does not apply them, which one it cannot read, such as a
/// `CASE` with a fairness condition in a branch, must not pass as.
fn translate_assumptions(spec: &Spec, domains: &Env, defs: &Definitions) -> Result<(), String> {
    let assumptions = behavior_assumptions(spec, domains, defs)
        .map_err(|e| format_eval_error(&e))?
        .formulas;
    let mut atoms = crate::ltl::AtomTable::new();
    let mut domain = |set: &Expr| {
        quantifier_elements(set, &spec.vars, domains, defs).map_err(|e| format_eval_error(&e))
    };
    let mut builder = crate::ltl::Builder {
        atoms: &mut atoms,
        defs,
        domain: &mut domain,
    };
    for assumption in &assumptions {
        builder
            .build(&assumption.formula, true)
            .map_err(|e| assumption_error(assumption.conjunct, &e))?;
    }
    Ok(())
}

const SHOWN_CONJUNCT_LENGTH: usize = 160;

fn assumption_error(conjunct: &Expr, message: &str) -> String {
    let written = crate::eval::format_expr_brief(conjunct);
    let mut shown: String = written.chars().take(SHOWN_CONJUNCT_LENGTH).collect();
    if shown.len() < written.len() {
        shown.push_str("...");
    }
    format!("the temporal conjunct `{shown}` of the specification cannot be applied: {message}")
}

/// The tableau formulas of the liveness properties, built before the state search
/// so a property the tableau checker cannot express is reported up front. The
/// `WF`/`SF` parts a legacy `*Spec` extraction leaves in a quantified formula are
/// fairness, already applied, not obligations; in a cfg `PROPERTY` they are
/// obligations and stay.
fn tableau_properties(
    spec: &Spec,
    domains: &Env,
    defs: &Definitions,
) -> Result<Vec<TableauProperty>, String> {
    let assumptions = behavior_assumptions(spec, domains, defs)
        .map_err(|e| format_eval_error(&e))?
        .formulas;
    let instances = loaded_instances();
    spec.liveness_properties
        .iter()
        .filter_map(|property| {
            if property.from_specification {
                crate::ast::without_fairness(&property.formula).map(|formula| (property, formula))
            } else {
                Some((property, property.formula.clone()))
            }
        })
        .map(|(property, formula)| {
            let describe = |e: String| format!("PROPERTY '{}': {e}", property.name);
            let formula = if crate::ast::has_temporal_operator(&formula) {
                crate::ast::expand_temporal_recursion(
                    &formula, &spec.vars, defs, &instances, domains,
                )
                .map_err(describe)?
            } else {
                Expr::Always(Box::new(Expr::Eventually(Box::new(formula))))
            };
            let mut atoms = crate::ltl::AtomTable::new();
            let mut domain = |set: &Expr| {
                quantifier_elements(set, &spec.vars, domains, defs)
                    .map_err(|e| format_eval_error(&e))
            };
            let mut builder = crate::ltl::Builder {
                atoms: &mut atoms,
                defs,
                domain: &mut domain,
            };
            let mut conjuncts = vec![builder.build(&formula, false).map_err(describe)?];
            for assumption in &assumptions {
                conjuncts.push(
                    builder
                        .build(&assumption.formula, true)
                        .map_err(|e| assumption_error(assumption.conjunct, &e))?,
                );
            }
            let violation = crate::ltl_check::compile(&crate::ltl::Ltl::And(conjuncts), &atoms)
                .map_err(describe)?;
            Ok(TableauProperty {
                name: property.name.clone(),
                violation,
                atoms,
            })
        })
        .collect()
}

/// Each liveness property checked by searching for a fair behavior that satisfies
/// the specification's temporal assumptions and violates the property.
fn tableau_liveness(
    spec: &Spec,
    domains: &Env,
    defs: &Definitions,
    properties: &[TableauProperty],
    graph: &StateGraph,
    table: &liveness::FairnessTable,
    time_exceeded: &dyn Fn() -> bool,
) -> Result<LivenessCheckOutcome, LivenessError> {
    let model = crate::ltl_check::Model {
        vars: &spec.vars,
        constants: domains,
        defs,
    };
    for property in properties {
        if time_exceeded() {
            return Ok(LivenessCheckOutcome::TimeExceeded);
        }
        let search = crate::ltl_check::find_behavior(
            graph,
            table,
            &property.violation,
            &property.atoms,
            &model,
            time_exceeded,
        )
        .map_err(LivenessError::property(&property.name))?;
        match search {
            crate::ltl_check::Search::Clean => {}
            crate::ltl_check::Search::OutOfTime => {
                return Ok(LivenessCheckOutcome::TimeExceeded);
            }
            crate::ltl_check::Search::Violation(lasso, fairness_info) => {
                let states_at = |indices: &[usize]| -> Vec<State> {
                    indices
                        .iter()
                        .filter_map(|&idx| graph.get_state(idx).cloned())
                        .collect()
                };
                return Ok(LivenessCheckOutcome::Violation(LivenessViolation {
                    prefix: states_at(&lasso.prefix),
                    cycle: states_at(&lasso.cycle),
                    property: property.name.to_string(),
                    fairness_info,
                }));
            }
        }
    }
    Ok(LivenessCheckOutcome::Ok)
}

/// The values of the set `domain` a quantifier around a temporal formula ranges over,
/// which is fixed at the start of the behavior.
fn quantifier_elements(
    domain: &Expr,
    vars: &[Arc<str>],
    domains: &Env,
    defs: &Definitions,
) -> Result<Vec<Value>, EvalError> {
    match crate::eval::eval_constant_domain(domain, vars, domains, defs)? {
        set @ (Value::Set(_) | Value::IntSet(_) | Value::InfiniteSet(_) | Value::LazySet(_)) => {
            Ok(crate::eval::every_element(&set)?.into_iter().collect())
        }
        other => Err(EvalError::domain_error(format!(
            "quantified fairness/liveness domain must evaluate to a set, got {other:?}"
        ))),
    }
}

/// What the specification assumes of its behaviors: the fairness conditions, which
/// the search for fair cycles applies, and every other temporal formula.
struct BehaviorAssumptions<'a> {
    fairness: Vec<crate::ast::FairnessConstraint>,
    formulas: Vec<Assumption<'a>>,
}

/// A temporal formula the specification assumes, with the conjunct it comes from.
struct Assumption<'a> {
    conjunct: &'a Expr,
    formula: Expr,
}

/// The instances [`prepare_spec`] resolved, as the expansion of temporal operators
/// reads them.
fn loaded_instances() -> crate::ast::InstanceDefinitions {
    let (resolved, parameterized) = crate::eval::loaded_instances();
    crate::ast::InstanceDefinitions {
        resolved,
        parameterized,
        ..Default::default()
    }
}

/// The registers of `TLCSet` that the fairness conditions of `spec` read.
fn registers_read_by_fairness(spec: &Spec, defs: &Definitions) -> ReadRegisters {
    let conditions = spec.fairness.iter().flat_map(|condition| match condition {
        crate::ast::FairnessConstraint::Weak(subscript, action)
        | crate::ast::FairnessConstraint::Strong(subscript, action) => [subscript, action],
    });
    let conditions = conditions
        .chain(&spec.temporal_assumptions)
        .chain(spec.quantified_fairness.iter().map(|(_, _, body)| body));
    ReadRegisters::of(conditions, defs)
}

/// The specification's temporal conjuncts once the constants are known: the
/// fairness conditions a constant `IF`, a quantifier or a recursive operator selects
/// are fairness as the ones written as conjuncts are, and what remains is left whole.
fn behavior_assumptions<'a>(
    spec: &'a Spec,
    domains: &Env,
    defs: &Definitions,
) -> Result<BehaviorAssumptions<'a>, EvalError> {
    let mut fairness = expand_fairness(spec, domains, defs)?;
    let mut formulas: Vec<Assumption<'a>> = Vec::new();
    if spec.temporal_assumptions.is_empty() {
        return Ok(BehaviorAssumptions { fairness, formulas });
    }
    let instances = loaded_instances();
    for conjunct in &spec.temporal_assumptions {
        let left_over = split_assumption(conjunct, spec, domains, defs, &instances, &mut fairness)
            .map_err(|e| {
                EvalError::domain_error(assumption_error(conjunct, &format_eval_error(&e)))
            })?;
        for formula in left_over {
            if !formulas.iter().any(|known| known.formula == formula) {
                formulas.push(Assumption { conjunct, formula });
            }
        }
    }
    Ok(BehaviorAssumptions { fairness, formulas })
}

/// Adds the fairness conditions `conjunct` holds to `fairness`, and returns the
/// formulas it leaves over.
fn split_assumption(
    conjunct: &Expr,
    spec: &Spec,
    domains: &Env,
    defs: &Definitions,
    instances: &crate::ast::InstanceDefinitions,
    fairness: &mut Vec<crate::ast::FairnessConstraint>,
) -> Result<Vec<Expr>, EvalError> {
    use crate::ast::FairnessConstraint;

    let expand = |formula: &Expr| {
        crate::ast::expand_temporal_recursion(formula, &spec.vars, defs, instances, domains)
            .map_err(EvalError::domain_error)
    };
    let mut push_fairness = |constraint: FairnessConstraint| {
        if !fairness.contains(&constraint) {
            fairness.push(constraint);
        }
    };
    let mut left_over = Vec::new();
    let mut pending = vec![expand(conjunct)?];
    while let Some(formula) = pending.pop() {
        match formula {
            Expr::And(l, r) => pending.extend([*r, *l]),
            Expr::Always(inner)
                if matches!(*inner, Expr::And(..) | Expr::Forall(..))
                    && crate::ast::has_temporal_operator(&inner) =>
            {
                match *inner {
                    Expr::And(l, r) => pending.extend([Expr::Always(r), Expr::Always(l)]),
                    Expr::Forall(var, domain, body) => {
                        pending.push(Expr::Forall(var, domain, Box::new(Expr::Always(body))))
                    }
                    _ => {}
                }
            }
            Expr::WeakFairness(subscript, action) => {
                push_fairness(FairnessConstraint::Weak(*subscript, *action))
            }
            Expr::StrongFairness(subscript, action) => {
                push_fairness(FairnessConstraint::Strong(*subscript, *action))
            }
            Expr::Forall(var, domain, body) => {
                for element in quantifier_elements(&domain, &spec.vars, domains, defs)?
                    .into_iter()
                    .rev()
                {
                    pending.push(expand(&crate::ast::with_value(&var, element, &body))?);
                }
            }
            Expr::Exists(ref var, ref domain, ref body)
                if crate::ast::has_temporal_operator(body) =>
            {
                match quantifier_elements(domain, &spec.vars, domains, defs)?.as_slice() {
                    [only] => {
                        let instance = crate::ast::with_value(var, only.clone(), body);
                        pending.push(expand(&instance)?);
                    }
                    _ => left_over.push(formula),
                }
            }
            other => left_over.push(other),
        }
    }
    Ok(left_over)
}

fn expand_fairness(
    spec: &Spec,
    domains: &Env,
    defs: &Definitions,
) -> Result<Vec<crate::ast::FairnessConstraint>, EvalError> {
    let mut fairness = spec.fairness.clone();
    let mut pending = spec.quantified_fairness.clone();
    while let Some((var, domain, body)) = pending.pop() {
        for element in quantifier_elements(&domain, &spec.vars, domains, defs)? {
            let concrete = crate::ast::with_value(&var, element, &body);
            crate::ast::collect_temporal(
                &concrete,
                &mut fairness,
                &mut Vec::new(),
                &mut pending,
                &mut Vec::new(),
            );
        }
    }
    Ok(fairness)
}

/// Instantiate each `\A x \in S : body` of a liveness property into the forms
/// `liveness::find_violation` checks, keeping the property's name on every instance;
/// an error when it has a shape that search has no form for.
fn expand_liveness(
    name: &Arc<str>,
    formula: &Expr,
    vars: &[Arc<str>],
    domains: &Env,
    defs: &Definitions,
    out: &mut Vec<(Arc<str>, Expr)>,
) -> Result<(), EvalError> {
    match formula {
        Expr::Forall(var, domain, body) if crate::ast::has_temporal_operator(body) => {
            for element in quantifier_elements(domain, vars, domains, defs)? {
                let concrete = crate::ast::with_value(var, element, body);
                let mut instances = Vec::new();
                crate::ast::collect_temporal(
                    &concrete,
                    &mut Vec::new(),
                    &mut instances,
                    &mut Vec::new(),
                    &mut Vec::new(),
                );
                for instance in &instances {
                    expand_liveness(name, instance, vars, domains, defs, out)?;
                }
            }
            Ok(())
        }
        _ if crate::ast::is_state_level(formula) => {
            out.push((name.clone(), formula.clone()));
            Ok(())
        }
        _ => {
            let form = crate::ast::liveness_form(formula).map_err(EvalError::domain_error)?;
            out.push((name.clone(), form));
            Ok(())
        }
    }
}

pub fn format_trace(trace: &[State], vars: &[Arc<str>]) -> String {
    let mut out = String::new();
    for (i, state) in trace.iter().enumerate() {
        out.push_str(&format!("State {}\n", i));
        for (vi, var) in vars.iter().enumerate() {
            if let Some(val) = state.values.get(vi) {
                out.push_str(&format!("  {} = {}\n", var, format_value(val)));
            }
        }
    }
    out
}

pub fn format_trace_with_diffs(trace: &[State], vars: &[Arc<str>]) -> String {
    format_trace_with_actions(trace, &[], vars)
}

pub fn format_trace_with_actions(
    trace: &[State],
    actions: &[Option<Arc<str>>],
    vars: &[Arc<str>],
) -> String {
    if trace.is_empty() {
        return String::new();
    }

    let max_var_len = vars.iter().map(|v| v.len()).max().unwrap_or(0);
    let total_states = trace.len();
    let last_idx = total_states - 1;

    let mut out = String::new();
    for (i, state) in trace.iter().enumerate() {
        let prev = if i > 0 { Some(&trace[i - 1]) } else { None };

        if i == last_idx && total_states > 1 {
            out.push_str(&format!("State {} of {} [FINAL]\n", i, last_idx));
        } else if total_states > 1 {
            out.push_str(&format!("State {} of {}\n", i, last_idx));
        } else {
            out.push_str(&format!("State {}\n", i));
        }

        for (vi, var) in vars.iter().enumerate() {
            if let Some(val) = state.values.get(vi) {
                let changed = prev.is_some_and(|p| p.values.get(vi) != Some(val));
                let marker = if changed { " *" } else { "" };
                let prev_val_str = if changed {
                    prev.and_then(|p| p.values.get(vi))
                        .map(|v| format!("  (was: {})", format_value(v)))
                        .unwrap_or_default()
                } else {
                    String::new()
                };
                out.push_str(&format!(
                    "  {:width$} = {}{}{}\n",
                    var,
                    format_value(val),
                    prev_val_str,
                    marker,
                    width = max_var_len
                ));
            }
        }

        if i < last_idx {
            let action_name = actions
                .get(i + 1)
                .and_then(|a| a.as_ref())
                .map(|s| s.as_ref())
                .unwrap_or("(unnamed)");
            out.push_str(&format!("\n  --[ {} ]-->\n\n", action_name));
        }
    }
    out
}

fn is_tla_identifier(s: &str) -> bool {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if c.is_ascii_alphabetic() || c == '_' => {}
        _ => return false,
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

pub fn format_value(val: &Value) -> String {
    ValueText(val).to_string()
}

/// A value written as TLA+.
struct ValueText<'a>(&'a Value);

impl std::fmt::Display for ValueText<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        stacker::maybe_grow(
            crate::eval::STACK_RED_ZONE,
            crate::eval::STACK_GROWTH,
            || self.write(f),
        )
    }
}

impl ValueText<'_> {
    fn write(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.0 {
            Value::Bool(true) => f.write_str("TRUE"),
            Value::Bool(false) => f.write_str("FALSE"),
            Value::Int(i) => write!(f, "{i}"),
            Value::Str(s) => f.write_str(&crate::ast::quote_string(s)),
            Value::Model(m) => write!(f, "{m}"),
            Value::IntSet(d) => f.write_str(d.name()),
            Value::InfiniteSet(set) => write!(f, "{set}"),
            Value::LazySet(set) => f.write_str(&crate::lazy_value::one_level(|| set.to_string())),
            Value::LazyFn(function) => write!(f, "{function}"),
            Value::Set(s) => {
                f.write_str("{")?;
                write_separated(f, ", ", s.iter(), |f, v| write!(f, "{}", ValueText(v)))?;
                f.write_str("}")
            }
            Value::Fn(function) => {
                f.write_str("(")?;
                write_separated(f, " @@ ", function.iter(), |f, (k, v)| {
                    write!(f, "{} :> {}", ValueText(k), ValueText(v))
                })?;
                f.write_str(")")
            }
            Value::Record(r) if r.keys().all(|k| is_tla_identifier(k)) => {
                f.write_str("[")?;
                write_separated(f, ", ", r.iter(), |f, (k, v)| {
                    write!(f, "{k} |-> {}", ValueText(v))
                })?;
                f.write_str("]")
            }
            Value::Record(r) => {
                f.write_str("(")?;
                write_separated(f, " @@ ", r.iter(), |f, (k, v)| {
                    write!(f, "{} :> {}", crate::ast::quote_string(k), ValueText(v))
                })?;
                f.write_str(")")
            }
            Value::Tuple(t) => {
                f.write_str("<<")?;
                write_separated(f, ", ", t.iter(), |f, v| write!(f, "{}", ValueText(v)))?;
                f.write_str(">>")
            }
        }
    }
}

fn write_separated<T>(
    f: &mut std::fmt::Formatter<'_>,
    separator: &str,
    items: impl Iterator<Item = T>,
    write_item: impl Fn(&mut std::fmt::Formatter<'_>, T) -> std::fmt::Result,
) -> std::fmt::Result {
    for (index, item) in items.enumerate() {
        if index > 0 {
            f.write_str(separator)?;
        }
        write_item(f, item)?;
    }
    Ok(())
}

const VALUE_NOTE_CHARS: usize = 200;

pub(crate) fn format_value_capped(val: &Value) -> String {
    let text = format_value(val);
    let Some((cut, _)) = text.char_indices().nth(VALUE_NOTE_CHARS) else {
        return text;
    };
    let (count, unit) = match val {
        Value::Set(s) => (s.len(), "element"),
        Value::Fn(f) => (f.len(), "element"),
        Value::Record(r) => (r.len(), "field"),
        Value::Tuple(t) => (t.len(), "element"),
        Value::Str(s) => (s.chars().count(), "character"),
        _ => (text.chars().count(), "character"),
    };
    let plural = if count == 1 { "" } else { "s" };
    let kept = text[..cut].trim_end_matches([',', ' ', '@']);
    format!("{kept}… ({count} {unit}{plural})")
}

pub fn format_eval_error(err: &EvalError) -> String {
    match err {
        EvalError::NotEnumerable { var, source, .. } => format!(
            "cannot enumerate the values of `{}'`\n  note: the only source for it is {}\n               help: give `{}'` a value directly, or draw it from a set the checker can enumerate",
            var, source, var
        ),
        EvalError::UndefinedVar { name, suggestion, .. } => {
            let mut msg = format!(
                "undefined variable `{}`",
                crate::substitution::InstanceAbstraction::written_variable(name)
            );
            if let Some(s) = suggestion {
                msg.push_str(&format!("\n  help: did you mean `{}`?", s));
            }
            msg
        }
        EvalError::TypeMismatch { expected, got, context, .. } => {
            let type_name = value_type_name(got);
            let mut msg = format!("type mismatch: expected {}, got {}", expected, type_name);
            if let Some(ctx) = context {
                msg.push_str(&format!(" (in {})", ctx));
            }
            msg
        }
        EvalError::DivisionByZero { .. } => "division by zero".to_string(),
        EvalError::EmptyChoose { .. } => {
            "CHOOSE found no satisfying value (domain may be empty or no element satisfies the predicate)".to_string()
        }
        EvalError::DomainError { message, .. }
        | EvalError::Incomparable { message, .. }
        | EvalError::Undecided { message, .. }
        | EvalError::Unparsed { message, .. } => message.clone(),
        EvalError::AssertionFailed { .. } => err.to_string(),
    }
}

fn value_type_name(val: &Value) -> &'static str {
    match val {
        Value::Bool(_) => "Bool",
        Value::Int(_) => "Int",
        Value::Str(_) => "Str",
        Value::Model(_) => "ModelValue",
        Value::Set(_) | Value::IntSet(_) | Value::InfiniteSet(_) | Value::LazySet(_) => "Set",
        Value::Fn(_) | Value::LazyFn(_) => "Function",
        Value::Record(_) => "Record",
        Value::Tuple(_) => "Sequence",
    }
}

pub fn eval_error_to_diagnostic(err: &EvalError) -> crate::diagnostic::Diagnostic {
    use crate::diagnostic::Diagnostic;
    let diag = match err {
        EvalError::NotEnumerable { var, source, .. } => {
            Diagnostic::error(format!("cannot enumerate the values of `{}`", var))
                .with_note(format!("the only source for it is {}", source))
                .with_help(format!(
                    "bind `{}` directly, or draw it from a set the checker can enumerate",
                    var
                ))
        }
        EvalError::UndefinedVar {
            name, suggestion, ..
        } => {
            let mut diag = Diagnostic::error(format!(
                "undefined variable `{}`",
                crate::substitution::InstanceAbstraction::written_variable(name)
            ));
            if let Some(s) = suggestion {
                diag = diag.with_help(format!("did you mean `{}`?", s));
            }
            diag
        }
        EvalError::TypeMismatch {
            expected,
            got,
            context,
            ..
        } => {
            let type_name = value_type_name(got);
            let msg = if let Some(ctx) = context {
                format!(
                    "type mismatch in {}: expected {}, got {}",
                    ctx, expected, type_name
                )
            } else {
                format!("type mismatch: expected {}, got {}", expected, type_name)
            };
            Diagnostic::error(msg).with_note(format!("value was: {}", format_value_capped(got)))
        }
        EvalError::DivisionByZero { .. } => Diagnostic::error("division by zero"),
        EvalError::EmptyChoose { .. } => Diagnostic::error("CHOOSE found no satisfying value")
            .with_help("the domain may be empty or no element satisfies the predicate"),
        EvalError::DomainError { message, .. }
        | EvalError::Incomparable { message, .. }
        | EvalError::Undecided { message, .. }
        | EvalError::Unparsed { message, .. } => Diagnostic::error(message.clone()),
        EvalError::AssertionFailed { .. } => Diagnostic::error(err.to_string()),
    };
    if let Some(span) = err.span() {
        diag.with_span(span)
    } else {
        diag
    }
}

fn json_string(s: &str) -> String {
    serde_json::Value::String(s.to_string()).to_string()
}

/// The JSON of a value in a counterexample. The object for a set or function that
/// is not a list of elements has `"elements": null`, which the object for a record
/// never has: no value is written as `null`.
pub fn value_to_json(val: &Value) -> String {
    stacker::maybe_grow(
        crate::eval::STACK_RED_ZONE,
        crate::eval::STACK_GROWTH,
        || json_of_value(val),
    )
}

fn json_of_value(val: &Value) -> String {
    match val {
        Value::Bool(b) => b.to_string(),
        Value::Int(i) => i.to_string(),
        Value::Str(s) => json_string(s),
        Value::Model(m) => format!("{{\"model_value\": {}}}", json_string(m)),
        Value::IntSet(d) => format!("{{\"symbolic_set\": \"{}\", \"elements\": null}}", d.name()),
        Value::InfiniteSet(set) => {
            let parts = set.describe();
            format!(
                "{{\"symbolic_set\": {}, \"elements\": null, \"base\": {}, \"without\": {}, \"with\": {}}}",
                json_string(&set.to_string()),
                json_string(parts.base),
                value_to_json(&Value::set(parts.missing)),
                value_to_json(&Value::set(parts.added))
            )
        }
        Value::LazySet(set) => {
            format!(
                "{{\"symbolic_set\": {}, \"elements\": null}}",
                json_string(&set.to_string())
            )
        }
        Value::LazyFn(function) => {
            format!(
                "{{\"symbolic_function\": {}, \"elements\": null}}",
                json_string(&function.to_string())
            )
        }
        Value::Set(s) => {
            let elems: Vec<_> = s.iter().map(value_to_json).collect();
            format!("[{}]", elems.join(", "))
        }
        Value::Fn(f) => {
            let pairs: Vec<_> = f
                .iter()
                .map(|(k, v)| {
                    format!(
                        "{{\"key\": {}, \"value\": {}}}",
                        value_to_json(k),
                        value_to_json(v)
                    )
                })
                .collect();
            format!("[{}]", pairs.join(", "))
        }
        Value::Record(r) => {
            let fields: Vec<_> = r
                .iter()
                .map(|(k, v)| format!("{}: {}", json_string(k), value_to_json(v)))
                .collect();
            format!("{{{}}}", fields.join(", "))
        }
        Value::Tuple(t) => {
            let elems: Vec<_> = t.iter().map(value_to_json).collect();
            format!("[{}]", elems.join(", "))
        }
    }
}

pub fn state_to_json(state: &State, vars: &[Arc<str>]) -> String {
    let fields: Vec<_> = vars
        .iter()
        .enumerate()
        .filter_map(|(i, var)| {
            state
                .values
                .get(i)
                .map(|val| format!("{}: {}", json_string(var), value_to_json(val)))
        })
        .collect();
    format!("{{{}}}", fields.join(", "))
}

pub fn trace_to_json(trace: &[State], vars: &[Arc<str>]) -> String {
    trace_to_json_with_actions(trace, &[], vars)
}

pub fn trace_to_json_with_actions(
    trace: &[State],
    actions: &[Option<Arc<str>>],
    vars: &[Arc<str>],
) -> String {
    let states: Vec<_> = trace
        .iter()
        .enumerate()
        .map(|(i, state)| {
            let action_str = actions
                .get(i)
                .and_then(|a| a.as_ref())
                .map(|s| json_string(s))
                .unwrap_or_else(|| "null".to_string());
            format!(
                "{{\"index\": {}, \"action\": {}, \"state\": {}}}",
                i,
                action_str,
                state_to_json(state, vars)
            )
        })
        .collect();
    format!("[{}]", states.join(", "))
}

fn is_boolean_shaped(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Lit(Value::Bool(_))
            | Expr::And(_, _)
            | Expr::Or(_, _)
            | Expr::Not(_)
            | Expr::Implies(_, _)
            | Expr::Equiv(_, _)
            | Expr::Eq(_, _)
            | Expr::Neq(_, _)
            | Expr::Lt(_, _)
            | Expr::Le(_, _)
            | Expr::Gt(_, _)
            | Expr::Ge(_, _)
            | Expr::In(_, _)
            | Expr::NotIn(_, _)
            | Expr::Subset(_, _)
            | Expr::SqSubseteq(_, _)
            | Expr::BagIn(_, _)
            | Expr::IsABag(_)
            | Expr::IsFiniteSet(_)
            | Expr::Forall(_, _, _)
            | Expr::Exists(_, _, _)
    )
}

fn predicate_is_used(spec: &Spec, name: &Arc<str>, def_body: &Expr) -> bool {
    let is_copy =
        |other: &str, body: &Expr| crate::ast::is_local_key_of(other, name) && body == def_body;
    let copies: Vec<&Arc<str>> = (spec.definitions.iter())
        .filter(|(other, (_, body))| is_copy(other, body))
        .map(|(other, _)| other)
        .collect();
    let uses = |e: &Expr| {
        expr_references(e, name)
            || copies.iter().any(|copy| expr_references(e, copy))
            || expr_contains(e, def_body)
    };
    if let Some(init) = &spec.init
        && uses(init)
    {
        return true;
    }
    if let Some(next) = &spec.next
        && uses(next)
    {
        return true;
    }
    if spec.invariants.iter().any(&uses) {
        return true;
    }
    if spec.liveness_properties.iter().any(|p| uses(&p.formula)) {
        return true;
    }
    if spec.safety_properties.iter().any(|p| match p {
        SafetyProperty::Init { predicate, .. } => uses(predicate),
        SafetyProperty::Action { formula, .. } => uses(formula),
    }) {
        return true;
    }
    if spec
        .quantified_fairness
        .iter()
        .any(|(_, l, r)| uses(l) || uses(r))
    {
        return true;
    }
    spec.definitions
        .iter()
        .any(|(other, (_, body))| other != name && !copies.contains(&other) && uses(body))
}

/// Whether an `init` for which no state was found has none, so that every property
/// holds. It may have some when the inference engine, which can miss states, looked
/// for them, or when a variable was given a value as if it were a constant. An `init` that is a
/// constant is refused, as in TLC.
fn has_no_behavior(
    init: &Expr,
    spec: &Spec,
    domains: &Env,
    defs: &Definitions,
    config: &CheckerConfig,
) -> bool {
    !config.use_inference_engine
        && (reads_variables(init, &spec.vars, defs) || crate::eval::uses_search_data(init, defs))
        && !spec.vars.iter().any(|var| domains.contains_key(var))
}

pub fn no_behavior_warning(spec: &Spec, result: &CheckResult) -> Option<String> {
    match result {
        CheckResult::Ok(stats) | CheckResult::PostconditionFailure(_, stats)
            if stats.states_generated == 0 && !spec.vars.is_empty() => Some(
            "no state satisfies Init, so the specification has no behavior and every invariant \
             and property holds"
                .to_string(),
        ),
        _ => None,
    }
}

pub fn unchecked_predicate_warning(spec: &Spec, config: &CheckerConfig) -> Option<String> {
    if !config.count_properties.is_empty()
        || !spec.liveness_properties.is_empty()
        || !spec.safety_properties.is_empty()
        || !spec.quantified_fairness.is_empty()
    {
        return None;
    }

    let candidates: Vec<&str> = spec
        .definitions
        .iter()
        .filter_map(|(name, (params, body))| {
            let body: &Expr = body;
            let looks_unchecked = params.is_empty()
                && crate::ast::definition_display(name) == **name
                && !spec.theorem_names.contains(name)
                && is_boolean_shaped(body)
                && spec.vars.iter().any(|v| expr_references(body, v))
                && !crate::ast::expr_contains_temporal(body)
                && !contains_prime_ref(body, &spec.definitions)
                && spec.init.as_ref() != Some(body)
                && spec.next.as_ref() != Some(body)
                && !spec.invariant_names.iter().flatten().any(|n| n == name)
                && !predicate_is_used(spec, name, body)
                && !config
                    .state_constraints
                    .iter()
                    .chain(config.view.iter())
                    .any(|e| e == body || expr_references(e, name));
            looks_unchecked.then_some(name.as_ref())
        })
        .collect();

    if candidates.is_empty() {
        return None;
    }

    let advice = match config.cfg_invariants {
        true => "List one under INVARIANT in the cfg to check it.",
        false => "Name one with an Inv or TypeOK prefix, or list it under INVARIANT in the cfg.",
    };
    Some(format!(
        "these definitions look like boolean predicates that may have been intended as invariants but are not being checked: {}. {advice}",
        candidates.join(", ")
    ))
}

pub fn property_violation_kind_name(kind: PropertyViolationKind) -> &'static str {
    match kind {
        PropertyViolationKind::Init => "init",
        PropertyViolationKind::Action => "action",
    }
}

fn stats_json(stats: &CheckStats) -> String {
    let mut stat_parts = vec![
        format!(r#""states_explored": {}"#, stats.states_explored),
        format!(r#""transitions": {}"#, stats.transitions),
        format!(r#""states_generated": {}"#, stats.states_generated),
        format!(r#""distinct_states": {}"#, stats.distinct_states),
        format!(r#""states_left_on_queue": {}"#, stats.states_left_on_queue),
        format!(r#""max_depth": {}"#, stats.max_depth_reached),
        format!(r#""elapsed_secs": {:.3}"#, stats.elapsed_secs),
    ];
    if stats.violation_count > 0 {
        stat_parts.push(format!(r#""violation_count": {}"#, stats.violation_count));
        let by_invariant: Vec<String> = stats
            .violations_by_invariant
            .iter()
            .map(|(name, count)| {
                let name_json = name
                    .as_ref()
                    .map(|n| json_string(n))
                    .unwrap_or_else(|| "null".to_string());
                format!(r#"{{"name": {}, "count": {}}}"#, name_json, count)
            })
            .collect();
        stat_parts.push(format!(
            r#""violations_by_invariant": [{}]"#,
            by_invariant.join(", ")
        ));
        if !stats.violations_by_property.is_empty() {
            let by_property: Vec<String> = stats
                .violations_by_property
                .iter()
                .map(|(name, count)| {
                    format!(r#"{{"name": {}, "count": {}}}"#, json_string(name), count)
                })
                .collect();
            stat_parts.push(format!(
                r#""violations_by_property": [{}]"#,
                by_property.join(", ")
            ));
        }
    }
    if let Some(failure) = &stats.postcondition_failure {
        stat_parts.push(format!(
            r#""postcondition_failure": {}"#,
            postcondition_failure_json(failure)
        ));
    }
    format!("{{{}}}", stat_parts.join(", "))
}

fn postcondition_failure_json(failure: &PostconditionFailure) -> String {
    let error = match &failure.error {
        Some(error) => json_string(&format_eval_error(error)),
        None => "null".to_string(),
    };
    format!(
        r#"{{"name": {}, "error": {error}}}"#,
        json_string(&failure.name)
    )
}

/// The `"stats"` member of a result and, when definitions are counted, the `"properties"` one.
fn outcome_json(stats: &CheckStats) -> String {
    let counted: Vec<String> = stats.property_stats.iter().map(property_json).collect();
    let properties = match counted.is_empty() {
        true => String::new(),
        false => format!(r#", "properties": [{}]"#, counted.join(", ")),
    };
    format!(r#""stats": {}{properties}"#, stats_json(stats))
}

fn property_json(property: &PropertyStats) -> String {
    let PropertyStats {
        name,
        satisfied,
        violated,
        errors,
        ..
    } = property;
    let total = satisfied + violated + errors;
    let ratio = match total {
        0 => 0.0,
        total => *satisfied as f64 / total as f64,
    };
    let depths: Vec<String> = property
        .depth_total
        .iter()
        .map(|(depth, total)| {
            let satisfied = property.depth_satisfied.get(depth).copied().unwrap_or(0);
            format!(r#"{{"depth": {depth}, "satisfied": {satisfied}, "total": {total}}}"#)
        })
        .collect();
    format!(
        r#"{{"name": {}, "satisfied": {satisfied}, "violated": {violated}, "errors": {errors}, "total": {total}, "ratio": {ratio:.3}, "depth_breakdown": [{}]}}"#,
        json_string(name),
        depths.join(", ")
    )
}

/// The JSON object for an `error` found before there is a [`CheckResult`].
pub fn error_to_json(error: &str) -> String {
    format!(r#"{{"status": "error", "error": {}}}"#, json_string(error))
}

pub fn check_result_to_json(result: &CheckResult, spec: &Spec) -> String {
    let stats_before_error = result
        .stats_before_error()
        .map(|stats| format!(", {}", outcome_json(stats)))
        .unwrap_or_default();
    match result {
        CheckResult::Ok(stats) => {
            let mut parts = Vec::new();
            let status = if !stats.violations_by_invariant.is_empty() {
                "invariant_violation"
            } else if !stats.violations_by_property.is_empty() {
                "property_violation"
            } else {
                "ok"
            };
            parts.push(format!(r#""status": "{}""#, status));

            parts.push(outcome_json(stats));

            if !stats.properties_checked.is_empty() {
                let names: Vec<String> = stats
                    .properties_checked
                    .iter()
                    .map(|name| json_string(name))
                    .collect();
                parts.push(format!(r#""properties_checked": [{}]"#, names.join(", ")));
            }

            format!("{{{}}}", parts.join(", "))
        }
        CheckResult::PostconditionFailure(failure, stats) => format!(
            r#"{{"status": "postcondition_violation", "postcondition": {}, {}}}"#,
            postcondition_failure_json(failure),
            outcome_json(stats)
        ),
        CheckResult::InvariantViolation(cex, stats) => {
            let inv_name = spec
                .invariant_names
                .get(cex.violated_invariant)
                .and_then(|n| n.as_ref())
                .map(|n| json_string(n))
                .unwrap_or_else(|| "null".to_string());
            format!(
                r#"{{"status": "invariant_violation", "invariant_index": {}, "invariant_name": {}, "trace": {}, {}}}"#,
                cex.violated_invariant,
                inv_name,
                trace_to_json_with_actions(&cex.trace, &cex.actions, &spec.vars),
                outcome_json(stats)
            )
        }
        CheckResult::RefinementViolation(violation, stats) => {
            let kind = if violation.at_init { "init" } else { "step" };
            format!(
                r#"{{"status": "refinement_violation", "alias": {}, "at": "{}", "trace": {}, {}}}"#,
                json_string(&violation.alias),
                kind,
                trace_to_json_with_actions(&violation.trace, &violation.actions, &spec.vars),
                outcome_json(stats)
            )
        }
        CheckResult::PropertyViolation(violation, stats) => {
            format!(
                r#"{{"status": "property_violation", "property": {}, "kind": "{}", "trace": {}, {}}}"#,
                json_string(&violation.property),
                property_violation_kind_name(violation.kind),
                trace_to_json_with_actions(&violation.trace, &violation.actions, &spec.vars),
                outcome_json(stats)
            )
        }
        CheckResult::Deadlock(trace, actions, stats) => {
            format!(
                r#"{{"status": "deadlock", "trace": {}, {}}}"#,
                trace_to_json_with_actions(trace, actions, &spec.vars),
                outcome_json(stats)
            )
        }
        CheckResult::InitError(e, _) => {
            format!(
                r#"{{"status": "init_error", "error": {}{stats_before_error}}}"#,
                json_string(&format_eval_error(e))
            )
        }
        CheckResult::SuccessorError(check, e, trace, actions, ..) => {
            format!(
                r#"{{"status": "{}", "error": {}, "trace": {}{stats_before_error}}}"#,
                check.json_status(),
                json_string(&format_eval_error(e)),
                trace_to_json_with_actions(trace, actions, &spec.vars)
            )
        }
        CheckResult::NextError(e, trace, actions, ..) => {
            format!(
                r#"{{"status": "next_error", "error": {}, "trace": {}{stats_before_error}}}"#,
                json_string(&format_eval_error(e)),
                trace_to_json_with_actions(trace, actions, &spec.vars)
            )
        }
        CheckResult::InvariantError(e, trace, actions, ..) => {
            format!(
                r#"{{"status": "invariant_error", "error": {}, "trace": {}{stats_before_error}}}"#,
                json_string(&format_eval_error(e)),
                trace_to_json_with_actions(trace, actions, &spec.vars)
            )
        }
        CheckResult::LivenessError(error, stats) => {
            let property = error
                .property
                .as_deref()
                .map_or("null".to_string(), json_string);
            format!(
                r#"{{"status": "liveness_error", "property": {}, "error": {}, {}}}"#,
                property,
                json_string(&format_eval_error(&error.error)),
                outcome_json(stats)
            )
        }
        CheckResult::MaxStatesExceeded { stats, .. } => {
            format!(
                r#"{{"status": "max_states_exceeded", {}}}"#,
                outcome_json(stats)
            )
        }
        CheckResult::MaxDepthExceeded { stats, .. } => {
            format!(
                r#"{{"status": "max_depth_exceeded", {}}}"#,
                outcome_json(stats)
            )
        }
        CheckResult::MaxTimeExceeded(stats) => {
            format!(
                r#"{{"status": "max_time_exceeded", {}}}"#,
                outcome_json(stats)
            )
        }
        CheckResult::NoInitialStates => r#"{"status": "no_initial_states"}"#.to_string(),
        CheckResult::PrepareError(PrepareSpecError::InstanceError(e)) => {
            format!(
                r#"{{"status": "instance_error", "error": {}}}"#,
                json_string(&format_eval_error(e))
            )
        }
        CheckResult::PrepareError(PrepareSpecError::ModuleParse(message)) => {
            format!(
                r#"{{"status": "parse_error", "error": {}}}"#,
                json_string(message)
            )
        }
        CheckResult::PrepareError(PrepareSpecError::MissingConstants(missing)) => {
            let names: Vec<_> = missing.iter().map(|c| json_string(c)).collect();
            format!(
                r#"{{"status": "missing_constants", "constants": [{}]}}"#,
                names.join(", ")
            )
        }
        CheckResult::PrepareError(PrepareSpecError::AssumeViolation(idx)) => {
            format!(
                r#"{{"status": "assume_violation", "assume_index": {}}}"#,
                idx
            )
        }
        CheckResult::PrepareError(PrepareSpecError::AssumeError(idx, e)) => {
            format!(
                r#"{{"status": "assume_error", "assume_index": {}, "error": {}}}"#,
                idx,
                json_string(&format_eval_error(e))
            )
        }
        CheckResult::PrepareError(PrepareSpecError::NonModelValueSymmetry(name, members)) => {
            let quoted: Vec<_> = members.iter().map(|m| json_string(m)).collect();
            format!(
                r#"{{"status": "non_model_value_symmetry", "constant": {}, "members": [{}]}}"#,
                json_string(name),
                quoted.join(", ")
            )
        }
        CheckResult::PrepareError(PrepareSpecError::InvalidSymmetry(name, reason)) => {
            format!(
                r#"{{"status": "invalid_symmetry", "symmetry": {}, "error": {}}}"#,
                json_string(name),
                json_string(reason)
            )
        }
        CheckResult::PrepareError(PrepareSpecError::RefinementConfigError(message)) => {
            format!(
                r#"{{"status": "refinement_config_error", "error": {}}}"#,
                json_string(message)
            )
        }
        CheckResult::PrepareError(PrepareSpecError::LivenessProperty(message)) => {
            format!(
                r#"{{"status": "liveness_property_error", "error": {}}}"#,
                json_string(message)
            )
        }
        CheckResult::PrepareError(
            PrepareSpecError::ConstantSubstitution(message)
            | PrepareSpecError::FalseConstant(message),
        ) => {
            format!(
                r#"{{"status": "config_error", "error": {}}}"#,
                json_string(message)
            )
        }
        CheckResult::PrepareError(error @ PrepareSpecError::ConstantPostcondition(_)) => {
            format!(
                r#"{{"status": "config_error", "error": {}}}"#,
                json_string(&error.describe(spec))
            )
        }
        CheckResult::PrepareError(PrepareSpecError::MissingInit) => {
            format!(
                r#"{{"status": "init_error", "error": {}}}"#,
                json_string(MISSING_INIT_MESSAGE)
            )
        }
        CheckResult::LivenessViolation(violation, stats) => {
            format!(
                r#"{{"status": "liveness_violation", "property": {}, "prefix": {}, "cycle": {}, {}}}"#,
                json_string(&violation.property),
                trace_to_json(&violation.prefix, &spec.vars),
                trace_to_json(&violation.cycle, &spec.vars),
                outcome_json(stats)
            )
        }
    }
}

/// The JSON that `--trace-json` writes: the states of a trace, each with the action that led to
/// it, or for a liveness violation those before the cycle and those of the cycle.
#[cfg(not(target_arch = "wasm32"))]
fn reported_trace_json(trace: &ReportedTrace<'_>, vars: &[Arc<str>]) -> String {
    match trace {
        ReportedTrace::Steps {
            states, actions, ..
        } => trace_to_json_with_actions(states, actions, vars),
        ReportedTrace::Lasso(violation) => format!(
            r#"{{"property": {}, "prefix": {}, "cycle": {}}}"#,
            json_string(&violation.property),
            trace_to_json(&violation.prefix, vars),
            trace_to_json(&violation.cycle, vars)
        ),
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub fn write_trace_json(
    path: &std::path::Path,
    trace: &ReportedTrace<'_>,
    vars: &[Arc<str>],
) -> std::io::Result<()> {
    use std::io::Write;
    let mut file = std::fs::File::create(path)?;
    writeln!(file, "{}", reported_trace_json(trace, vars))
}

/// Writes `trace` for `--replay`. That of a liveness violation goes once around the cycle, back
/// to its first state.
#[cfg(not(target_arch = "wasm32"))]
pub fn write_counterexample_json(
    path: &std::path::Path,
    trace: &ReportedTrace<'_>,
    spec_path: &str,
    spec: &Spec,
) -> std::io::Result<()> {
    use std::io::Write;
    let mut file = std::fs::File::create(path)?;
    let (invariant, property, actions) = match trace {
        ReportedTrace::Steps {
            actions,
            violated_invariant,
            violated_property,
            ..
        } => (*violated_invariant, *violated_property, *actions),
        ReportedTrace::Lasso(violation) => (None, Some(violation.property.as_str()), &[][..]),
    };
    let property = property
        .map(|name| format!(r#""property": {}, "#, json_string(name)))
        .unwrap_or_default();
    let states: Vec<&State> = match trace {
        ReportedTrace::Steps { states, .. } => states.iter().collect(),
        ReportedTrace::Lasso(violation) => {
            let around = violation
                .cycle
                .iter()
                .skip(1)
                .chain(violation.cycle.first());
            violation.prefix.iter().chain(around).collect()
        }
    };
    let null = || "null".to_string();
    let entries: Vec<String> = states
        .iter()
        .enumerate()
        .map(|(i, state)| {
            let action = actions.get(i).and_then(Option::as_deref);
            format!(
                "{{\"action\": {}, \"state\": {}}}",
                action.map_or_else(null, json_string),
                state_to_json(state, &spec.vars)
            )
        })
        .collect();
    let invariant_name = invariant
        .and_then(|index| spec.invariant_names.get(index))
        .and_then(Option::as_deref);
    let vars: Vec<String> = spec.vars.iter().map(|name| json_string(name)).collect();
    writeln!(
        file,
        r#"{{"spec_file": {}, "invariant": {}, "violated_invariant_index": {}, {property}"vars": [{}], "trace": [{}]}}"#,
        json_string(spec_path),
        invariant_name.map_or_else(null, json_string),
        invariant.map_or_else(null, |index| index.to_string()),
        vars.join(", "),
        entries.join(", ")
    )
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use crate::ast::Expr;

    #[test]
    fn a_large_value_note_is_capped_with_its_size() {
        let set = Value::set((1..=20_000).map(Value::Int).collect());
        let note = format_value_capped(&set);
        assert!(note.starts_with("{1, 2, 3, "), "{note}");
        assert!(note.ends_with(", 51, 52… (20000 elements)"), "{note}");
    }

    #[test]
    fn a_small_value_note_is_printed_whole() {
        let set = Value::set((1..=3).map(Value::Int).collect());
        assert_eq!(format_value_capped(&set), "{1, 2, 3}");
    }

    #[test]
    fn a_capped_singleton_note_counts_one_element() {
        let inner = Value::set((1..=3000).map(Value::Int).collect());
        let note = format_value_capped(&Value::set([inner].into_iter().collect()));
        assert!(note.ends_with("… (1 element)"), "{note}");
    }

    #[test]
    fn a_type_mismatch_note_is_capped() {
        let error = EvalError::TypeMismatch {
            expected: "Int",
            got: Value::set((1..=20_000).map(Value::Int).collect()),
            context: None,
            span: None,
        };
        let rendered = eval_error_to_diagnostic(&error).render_simple();
        assert!(rendered.contains("value was: {1, 2, 3, "), "{rendered}");
        assert!(rendered.contains("… (20000 elements)"), "{rendered}");
        assert!(rendered.len() < 400, "{} bytes", rendered.len());
    }

    #[test]
    fn a_long_string_note_is_cut_on_a_character_boundary() {
        let text: String = "é".repeat(500);
        let note = format_value_capped(&Value::Str(text.into()));
        assert!(note.ends_with("… (500 characters)"), "{note}");
        assert_eq!(
            note.chars().count(),
            VALUE_NOTE_CHARS + "… (500 characters)".chars().count()
        );
    }

    #[test]
    fn json_output_escapes_control_characters_in_errors() {
        let spec = Spec {
            vars: vec![],
            constants: vec![],
            extends: vec![],
            definitions: BTreeMap::new(),
            assumes: vec![],
            assume_sites: vec![],
            instances: vec![],
            init: None,
            next: None,
            invariants: vec![],
            invariant_names: vec![],
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };
        let result = CheckResult::InitError(
            EvalError::domain_error("line one\nline \"two\"\t"),
            CheckStats::default(),
        );
        let json = check_result_to_json(&result, &spec);
        let parsed: serde_json::Value = serde_json::from_str(&json).expect("valid JSON");
        assert!(
            parsed["error"]
                .as_str()
                .is_some_and(|e| e.contains("line one\nline \"two\""))
        );
    }

    fn var(name: &str) -> Arc<str> {
        Arc::from(name)
    }

    fn lit_int(n: i64) -> Expr {
        Expr::Lit(Value::Int(n))
    }

    fn lit_bool(b: bool) -> Expr {
        Expr::Lit(Value::Bool(b))
    }

    fn var_expr(name: &str) -> Expr {
        Expr::Var(var(name))
    }

    fn prime_expr(name: &str) -> Expr {
        Expr::Prime(var(name))
    }

    fn labeled_action(name: &str, e: Expr) -> Expr {
        Expr::LabeledAction(var(name), Box::new(e))
    }

    fn fn_call0(name: &str) -> Expr {
        Expr::FnCall(var(name), vec![])
    }

    fn eq(l: Expr, r: Expr) -> Expr {
        Expr::Eq(Box::new(l), Box::new(r))
    }

    fn and(l: Expr, r: Expr) -> Expr {
        Expr::And(Box::new(l), Box::new(r))
    }

    fn or(l: Expr, r: Expr) -> Expr {
        Expr::Or(Box::new(l), Box::new(r))
    }

    fn le(l: Expr, r: Expr) -> Expr {
        Expr::Le(Box::new(l), Box::new(r))
    }

    fn lt(l: Expr, r: Expr) -> Expr {
        Expr::Lt(Box::new(l), Box::new(r))
    }

    fn add(l: Expr, r: Expr) -> Expr {
        Expr::Add(Box::new(l), Box::new(r))
    }

    fn in_set(elem: Expr, set: Expr) -> Expr {
        Expr::In(Box::new(elem), Box::new(set))
    }

    fn set_range(lo: Expr, hi: Expr) -> Expr {
        Expr::SetRange(Box::new(lo), Box::new(hi))
    }

    #[test]
    fn counter_passes() {
        let spec = Spec {
            vars: vec![var("count")],
            constants: vec![],
            extends: vec![],
            definitions: BTreeMap::new(),
            assumes: vec![],
            assume_sites: vec![],
            instances: vec![],
            init: Some(eq(var_expr("count"), lit_int(0))),
            next: Some(and(
                in_set(var_expr("count"), set_range(lit_int(0), lit_int(2))),
                eq(prime_expr("count"), add(var_expr("count"), lit_int(1))),
            )),
            invariants: vec![le(var_expr("count"), lit_int(3))],
            invariant_names: vec![None],
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let domains = Env::new();
        let config = CheckerConfig {
            allow_deadlock: true,
            ..CheckerConfig::default()
        };
        let result = check(&spec, &domains, &config);

        match result {
            CheckResult::Ok(stats) => {
                assert_eq!(stats.states_explored, 4);
                assert_eq!(stats.transitions, 3);
            }
            other => panic!("expected Ok, got {:?}", other),
        }
    }

    #[test]
    fn json_status_reflects_violations_under_continue() {
        let spec = Spec {
            vars: vec![var("count")],
            constants: vec![],
            extends: vec![],
            definitions: BTreeMap::new(),
            assumes: vec![],
            assume_sites: vec![],
            instances: vec![],
            init: Some(eq(var_expr("count"), lit_int(0))),
            next: Some(and(
                in_set(var_expr("count"), set_range(lit_int(0), lit_int(2))),
                eq(prime_expr("count"), add(var_expr("count"), lit_int(1))),
            )),
            invariants: vec![le(var_expr("count"), lit_int(1))],
            invariant_names: vec![None],
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let domains = Env::new();
        let config = CheckerConfig {
            allow_deadlock: true,
            continue_on_violation: true,
            ..CheckerConfig::default()
        };
        let result = check(&spec, &domains, &config);

        match &result {
            CheckResult::Ok(stats) => assert!(stats.violation_count > 0),
            other => panic!("expected Ok with recorded violations, got {:?}", other),
        }

        let json = check_result_to_json(&result, &spec);
        assert!(
            json.contains(r#""status": "invariant_violation""#),
            "status must reflect the recorded violations, got: {json}"
        );
    }

    fn spec_with(invariants: Vec<Expr>) -> Spec {
        let init = eq(var_expr("x"), lit_int(0));
        let safety = le(var_expr("x"), lit_int(1));
        let mut definitions = BTreeMap::new();
        definitions.insert(var("Init"), (vec![], Arc::new(init.clone())));
        definitions.insert(var("Safety"), (vec![], Arc::new(safety)));
        let invariant_names = invariants.iter().map(|_| None).collect();
        Spec {
            vars: vec![var("x")],
            constants: vec![],
            extends: vec![],
            definitions,
            assumes: vec![],
            assume_sites: vec![],
            instances: vec![],
            init: Some(init),
            next: None,
            invariants,
            invariant_names,
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        }
    }

    #[test]
    fn warns_for_boolean_def_when_nothing_checked() {
        let msg = unchecked_predicate_warning(&spec_with(vec![]), &CheckerConfig::default())
            .expect("should warn when nothing is checked");
        assert!(msg.contains("Safety"), "got: {msg}");
        assert!(!msg.contains("Init"), "init must be excluded: {msg}");
    }

    #[test]
    fn no_warning_when_an_invariant_is_present() {
        let spec = spec_with(vec![le(var_expr("x"), lit_int(1))]);
        assert!(unchecked_predicate_warning(&spec, &CheckerConfig::default()).is_none());
    }

    #[test]
    fn no_warning_when_count_properties_present() {
        assert!(
            unchecked_predicate_warning(
                &spec_with(vec![]),
                &CheckerConfig {
                    count_properties: vec![Arc::from("Counted")],
                    ..Default::default()
                }
            )
            .is_none()
        );
    }

    #[test]
    fn no_warning_for_a_cfg_constraint() {
        let config = CheckerConfig {
            state_constraints: vec![le(var_expr("x"), lit_int(1))],
            ..Default::default()
        };
        assert!(unchecked_predicate_warning(&spec_with(vec![]), &config).is_none());
    }

    #[test]
    fn warns_for_a_predicate_whose_body_only_appears_inside_a_constraint() {
        let config = CheckerConfig {
            state_constraints: vec![and(
                le(var_expr("x"), lit_int(1)),
                le(var_expr("x"), lit_int(4)),
            )],
            ..Default::default()
        };
        let msg = unchecked_predicate_warning(&spec_with(vec![]), &config)
            .expect("Safety is not the constraint, only part of its text");
        assert!(msg.contains("Safety"), "got: {msg}");
    }

    #[test]
    fn advice_under_a_cfg_invariant_list_is_to_list_the_definition() {
        let spec = spec_with(vec![le(var_expr("x"), lit_int(3))]);
        let config = CheckerConfig {
            cfg_invariants: true,
            ..Default::default()
        };
        let msg = unchecked_predicate_warning(&spec, &config).expect("Safety is not checked");
        assert!(msg.contains("List one under INVARIANT"), "got: {msg}");
        assert!(
            !msg.contains("prefix"),
            "renaming does not help under a cfg list: {msg}"
        );
    }

    #[test]
    fn warns_for_misnamed_invariant_even_when_another_is_checked() {
        let spec = spec_with(vec![le(var_expr("x"), lit_int(3))]);
        let msg = unchecked_predicate_warning(&spec, &CheckerConfig::default())
            .expect("a dangling misnamed invariant should warn even alongside a checked one");
        assert!(msg.contains("Safety"), "got: {msg}");
    }

    #[test]
    fn no_warning_for_helper_predicate_inlined_into_next() {
        let init = eq(var_expr("x"), lit_int(0));
        let guard = lt(var_expr("x"), lit_int(5));
        let next = and(
            eq(prime_expr("x"), add(var_expr("x"), lit_int(1))),
            guard.clone(),
        );
        let mut definitions = BTreeMap::new();
        definitions.insert(var("Init"), (vec![], Arc::new(init.clone())));
        definitions.insert(var("Next"), (vec![], Arc::new(next.clone())));
        definitions.insert(var("Guard"), (vec![], Arc::new(guard)));
        let spec = Spec {
            vars: vec![var("x")],
            constants: vec![],
            extends: vec![],
            definitions,
            assumes: vec![],
            assume_sites: vec![],
            instances: vec![],
            init: Some(init),
            next: Some(next),
            invariants: vec![le(var_expr("x"), lit_int(10))],
            invariant_names: vec![None],
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };
        assert!(
            unchecked_predicate_warning(&spec, &CheckerConfig::default()).is_none(),
            "an inlined helper predicate must not be flagged as an unchecked invariant"
        );
    }

    #[test]
    fn no_warning_for_temporal_spec_formula() {
        let init = eq(var_expr("x"), lit_int(0));
        let next = eq(prime_expr("x"), add(var_expr("x"), lit_int(1)));
        let temporal = and(
            init.clone(),
            Expr::BoxAction(Box::new(next.clone()), Box::new(Expr::Var(var("x")))),
        );
        let mut definitions = BTreeMap::new();
        definitions.insert(var("Init"), (vec![], Arc::new(init.clone())));
        definitions.insert(var("Next"), (vec![], Arc::new(next.clone())));
        definitions.insert(var("Spec"), (vec![], Arc::new(temporal)));
        let spec = Spec {
            vars: vec![var("x")],
            constants: vec![],
            extends: vec![],
            definitions,
            assumes: vec![],
            assume_sites: vec![],
            instances: vec![],
            init: Some(init),
            next: Some(next),
            invariants: vec![le(var_expr("x"), lit_int(10))],
            invariant_names: vec![None],
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };
        assert!(
            unchecked_predicate_warning(&spec, &CheckerConfig::default()).is_none(),
            "a temporal specification formula must not be flagged as an unchecked invariant"
        );
    }

    #[test]
    fn export_dot_string_produces_graph() {
        let spec = Spec {
            vars: vec![var("count")],
            constants: vec![],
            extends: vec![],
            definitions: BTreeMap::new(),
            assumes: vec![],
            assume_sites: vec![],
            instances: vec![],
            init: Some(eq(var_expr("count"), lit_int(0))),
            next: Some(and(
                in_set(var_expr("count"), set_range(lit_int(0), lit_int(2))),
                eq(prime_expr("count"), add(var_expr("count"), lit_int(1))),
            )),
            invariants: vec![le(var_expr("count"), lit_int(3))],
            invariant_names: vec![None],
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let domains = Env::new();
        let config = CheckerConfig {
            allow_deadlock: true,
            export_dot_string: true,
            ..CheckerConfig::default()
        };
        let result = check(&spec, &domains, &config);

        match result {
            CheckResult::Ok(stats) => {
                let dot = stats.dot_graph.expect("dot_graph should be Some");
                assert!(dot.contains("digraph StateGraph"));
                assert!(dot.contains("s0"));
                assert!(dot.contains("s0 -> s1"));
            }
            other => panic!("expected Ok, got {:?}", other),
        }
    }

    #[test]
    fn export_dot_includes_back_edges() {
        let spec = Spec {
            vars: vec![var("count")],
            constants: vec![],
            extends: vec![],
            definitions: BTreeMap::new(),
            assumes: vec![],
            assume_sites: vec![],
            instances: vec![],
            init: Some(eq(var_expr("count"), lit_int(0))),
            next: Some(eq(
                prime_expr("count"),
                Expr::Mod(
                    Box::new(add(var_expr("count"), lit_int(1))),
                    Box::new(lit_int(3)),
                ),
            )),
            invariants: vec![lit_bool(true)],
            invariant_names: vec![None],
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let domains = Env::new();
        let config = CheckerConfig {
            allow_deadlock: true,
            export_dot_string: true,
            ..CheckerConfig::default()
        };
        let result = check(&spec, &domains, &config);

        match result {
            CheckResult::Ok(stats) => {
                assert_eq!(stats.states_explored, 3);
                let dot = stats.dot_graph.expect("dot_graph should be Some");
                assert!(dot.contains("s0 -> s1"), "missing edge 0→1");
                assert!(dot.contains("s1 -> s2"), "missing edge 1→2");
                assert!(dot.contains("s2 -> s0"), "missing back-edge 2→0");
            }
            other => panic!("expected Ok, got {:?}", other),
        }
    }

    #[test]
    fn counter_fails_invariant() {
        let spec = Spec {
            vars: vec![var("count")],
            constants: vec![],
            extends: vec![],
            definitions: BTreeMap::new(),
            assumes: vec![],
            assume_sites: vec![],
            instances: vec![],
            init: Some(eq(var_expr("count"), lit_int(0))),
            next: Some(and(
                in_set(var_expr("count"), set_range(lit_int(0), lit_int(4))),
                eq(prime_expr("count"), add(var_expr("count"), lit_int(1))),
            )),
            invariants: vec![le(var_expr("count"), lit_int(3))],
            invariant_names: vec![None],
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let domains = Env::new();
        let config = CheckerConfig::default();
        let result = check(&spec, &domains, &config);

        match result {
            CheckResult::InvariantViolation(cex, _stats) => {
                assert_eq!(cex.violated_invariant, 0);
                assert_eq!(cex.trace.len(), 5);
                let final_state = cex.trace.last().unwrap();
                assert_eq!(final_state.values.first(), Some(&Value::Int(4)));
            }
            other => panic!("expected InvariantViolation, got {:?}", other),
        }
    }

    #[test]
    fn two_bit_counter() {
        let spec = Spec {
            vars: vec![var("lo"), var("hi")],
            constants: vec![],
            extends: vec![],
            definitions: BTreeMap::new(),
            assumes: vec![],
            assume_sites: vec![],
            instances: vec![],
            init: Some(and(
                eq(var_expr("lo"), lit_int(0)),
                eq(var_expr("hi"), lit_int(0)),
            )),
            next: Some(or(
                and(
                    lt(var_expr("lo"), lit_int(1)),
                    and(
                        eq(prime_expr("lo"), add(var_expr("lo"), lit_int(1))),
                        eq(prime_expr("hi"), var_expr("hi")),
                    ),
                ),
                and(
                    eq(var_expr("lo"), lit_int(1)),
                    and(
                        eq(prime_expr("lo"), lit_int(0)),
                        eq(prime_expr("hi"), add(var_expr("hi"), lit_int(1))),
                    ),
                ),
            )),
            invariants: vec![
                le(var_expr("lo"), lit_int(1)),
                le(var_expr("hi"), lit_int(1)),
            ],
            invariant_names: vec![None, None],
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let domains = Env::new();
        let config = CheckerConfig::default();
        let result = check(&spec, &domains, &config);

        match result {
            CheckResult::InvariantViolation(cex, _stats) => {
                assert_eq!(cex.violated_invariant, 1);
                let final_state = cex.trace.last().unwrap();
                assert_eq!(final_state.values.get(1), Some(&Value::Int(2)));
            }
            other => panic!("expected InvariantViolation, got {:?}", other),
        }
    }

    #[test]
    fn deadlock_spec_allowed() {
        let spec = Spec {
            vars: vec![var("x")],
            constants: vec![],
            extends: vec![],
            definitions: BTreeMap::new(),
            assumes: vec![],
            assume_sites: vec![],
            instances: vec![],
            init: Some(eq(var_expr("x"), lit_int(0))),
            next: Some(and(
                eq(var_expr("x"), lit_int(99)),
                eq(prime_expr("x"), lit_int(100)),
            )),
            invariants: vec![lit_bool(true)],
            invariant_names: vec![None],
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let domains = Env::new();
        let config = CheckerConfig {
            allow_deadlock: true,
            ..CheckerConfig::default()
        };
        let result = check(&spec, &domains, &config);

        match result {
            CheckResult::Ok(stats) => {
                assert_eq!(stats.states_explored, 1);
                assert_eq!(stats.transitions, 0);
            }
            other => panic!("expected Ok (deadlock allowed), got {:?}", other),
        }
    }

    #[test]
    fn deadlock_detected() {
        let spec = Spec {
            vars: vec![var("x")],
            constants: vec![],
            extends: vec![],
            definitions: BTreeMap::new(),
            assumes: vec![],
            assume_sites: vec![],
            instances: vec![],
            init: Some(eq(var_expr("x"), lit_int(0))),
            next: Some(and(
                lt(var_expr("x"), lit_int(2)),
                eq(prime_expr("x"), add(var_expr("x"), lit_int(1))),
            )),
            invariants: vec![lit_bool(true)],
            invariant_names: vec![None],
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let result = check(&spec, &Env::new(), &CheckerConfig::default());
        match result {
            CheckResult::Deadlock(trace, _, _) => {
                assert_eq!(trace.len(), 3);
                let final_state = trace.last().unwrap();
                assert_eq!(final_state.values.first(), Some(&Value::Int(2)));
            }
            other => panic!("expected Deadlock, got {:?}", other),
        }
    }

    #[test]
    fn format_trace_output() {
        let state = State {
            values: vec![
                Value::Int(42),
                Value::set([Value::Int(1), Value::Int(2)].into()),
            ],
        };

        let trace = vec![state];
        let vars = vec![var("x"), var("y")];
        let output = format_trace(&trace, &vars);

        assert!(output.contains("State 0"));
        assert!(output.contains("x = 42"));
        assert!(output.contains("y = {1, 2}"));
    }

    #[test]
    fn counterexample_actions_alignment() {
        // Case 1: Violation in initial state
        // Init == x = 1
        // Action == x' = x
        // Next == Action
        // Invariant == x < 1
        let spec1 = Spec {
            vars: vec![var("x")],
            constants: vec![],
            extends: vec![],
            definitions: BTreeMap::from([(
                Arc::from("Action"),
                (vec![], Arc::new(eq(prime_expr("x"), var_expr("x")))),
            )]),
            assumes: vec![],
            assume_sites: vec![],
            instances: vec![],
            init: Some(eq(var_expr("x"), lit_int(1))),
            next: Some(labeled_action("Action", fn_call0("Action"))),
            invariants: vec![lt(var_expr("x"), lit_int(1))],
            invariant_names: vec![None],
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let result1 = check(&spec1, &Env::new(), &CheckerConfig::default());
        match result1 {
            CheckResult::InvariantViolation(cex, _) => {
                assert_eq!(cex.trace.len(), 1);
                assert_eq!(cex.actions.len(), 1);
                assert_eq!(cex.actions[0], None);
                assert_eq!(cex.trace[0].values[0], Value::Int(1));
            }
            res => panic!(
                "Expected invariant violation in initial state, got {:?}",
                res
            ),
        }

        // Case 2: Violation in second state
        // Init: x = 0
        // Action == x = 0 /\ x' = 1
        // Next == Action
        // Invariant == x < 1
        let spec2 = Spec {
            vars: vec![var("x")],
            constants: vec![],
            extends: vec![],
            definitions: BTreeMap::from([(
                Arc::from("Action"),
                (
                    vec![],
                    Arc::new(and(
                        eq(var_expr("x"), lit_int(0)),
                        eq(prime_expr("x"), lit_int(1)),
                    )),
                ),
            )]),
            assumes: vec![],
            assume_sites: vec![],
            instances: vec![],
            init: Some(eq(var_expr("x"), lit_int(0))),
            next: Some(labeled_action("Action", fn_call0("Action"))),
            invariants: vec![lt(var_expr("x"), lit_int(1))],
            invariant_names: vec![None],
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let result2 = check(&spec2, &Env::new(), &CheckerConfig::default());
        match result2 {
            CheckResult::InvariantViolation(cex, _) => {
                assert_eq!(cex.trace.len(), 2);
                assert_eq!(cex.actions.len(), 2);
                assert_eq!(cex.actions[0], None);
                assert_eq!(cex.actions[1], Some(Arc::from("Action")));
                assert_eq!(cex.trace[0].values[0], Value::Int(0));
                assert_eq!(cex.trace[1].values[0], Value::Int(1));
            }
            res => panic!(
                "Expected invariant violation in second state, got {:?}",
                res
            ),
        }
    }

    /// A quantifier around a formula that calls no recursive operator keeps its form,
    /// so the size limit of the expansion does not count its instances.
    #[test]
    fn a_large_quantifier_without_recursion_is_not_expanded() {
        let conjuncts: Vec<String> = (0..60).map(|k| format!("i + j + {k} >= 0")).collect();
        let source = format!(
            "---- MODULE M ----\n\
            EXTENDS Naturals\n\
            VARIABLE x\n\
            Prop == \\A i \\in 1..200 : \\A j \\in 1..200 : <>(x = 1 /\\ {})\n\
            ====\n",
            conjuncts.join(" /\\ ")
        );
        let spec = crate::parser::parse(&source).unwrap();
        let (_, property) = &spec.definitions[&Arc::from("Prop")];
        let expanded = crate::ast::expand_temporal_recursion(
            property,
            &spec.vars,
            &spec.definitions,
            &crate::ast::InstanceDefinitions::default(),
            &Env::new(),
        );
        assert_eq!(expanded.as_ref(), Ok(property.as_ref()));
    }
}
