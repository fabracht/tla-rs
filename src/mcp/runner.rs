use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::Source;
use crate::ast::{Env, Expr, Spec};
use crate::checker::{
    CheckResult, CheckStats, CheckerConfig, Counterexample, LivenessEngine, MISSING_INIT_MESSAGE,
    PostconditionFailure, PrepareSpecError, PropertyStats, PropertyViolationKind, check,
};
use crate::config::{
    apply_config, is_replaced_set, leave_out_invariants, names_a_definition, override_operators,
    override_operators_without_cfg, parse_cfg, parse_constant_value,
};
use crate::demo::{self, Beat, BeatReport, Manifest, run_beat};
use crate::eval::EvalError;
use crate::liveness::LivenessViolation;
use crate::parser::{ParseError, parse_expr_about, parse_root};
use crate::scenario::{ScenarioResult, execute_scenario_with, parse_scenario_for};

use super::SCHEMA_VERSION;
use super::schema::{
    ActionSummary, AppendBeatInput, AppendBeatOutput, AssertionSummary, BeatSummary, CheckOutcome,
    CheckSpecInput, CheckSpecOutput, CheckStatsSummary, ConstantBinding, DemoStatus,
    DemoTraceState, ErrorPhase, ExportDemoDocInput, ExportDemoDocOutput, ExportDemoHtmlInput,
    ExportDemoHtmlOutput, InvariantSummary, LimitKind, ListInvariantsInput, ListInvariantsOutput,
    LivenessEngineInput, ParseWarning, PropertySummary, PropertyViolationKindOutput,
    ReplayScenarioInput, ReplayScenarioOutput, ScenarioFailureInfo, ScenarioTraceState, SourceSpan,
    SpecSummary, StateSnapshot, StructuredError, TlaValue, ValidateDemoInput, ValidateDemoOutput,
    ValidateSpecInput, ValidateSpecOutput, VariantRunSummary, ViolationKind, ViolationSummary,
};

pub struct LoadedSpec {
    pub spec: Spec,
    pub source: Source,
    pub domains: Env,
    pub spec_path: PathBuf,
    pub checker_config: CheckerConfig,
    pub warnings: Vec<ParseWarning>,
    unparsed_constraint: Option<ParseError>,
}

pub struct FailedLoad {
    pub error: StructuredError,
    pub warnings: Vec<ParseWarning>,
}

impl From<StructuredError> for FailedLoad {
    fn from(error: StructuredError) -> Self {
        Self {
            error,
            warnings: Vec::new(),
        }
    }
}

struct ConfiguredSpec {
    spec: Spec,
    domains: Env,
    checker_config: CheckerConfig,
    warnings: Vec<String>,
    unparsed_constraint: Option<ParseError>,
}

pub fn prepare(
    spec_path: &str,
    config_path: Option<&str>,
    user_constants: &BTreeMap<String, String>,
    liveness_engine: LivenessEngine,
) -> Result<LoadedSpec, FailedLoad> {
    prepare_constrained(
        spec_path,
        config_path,
        user_constants,
        liveness_engine,
        None,
    )
}

/// [`prepare`], with `state_constraint` after the constraints of the cfg.
fn prepare_constrained(
    spec_path: &str,
    config_path: Option<&str>,
    user_constants: &BTreeMap<String, String>,
    liveness_engine: LivenessEngine,
    state_constraint: Option<&str>,
) -> Result<LoadedSpec, FailedLoad> {
    crate::intern::clear();
    let path = PathBuf::from(spec_path);
    let contents = fs::read_to_string(&path)
        .map_err(|e| StructuredError::io(format!("failed to read {}: {}", spec_path, e)))?;
    let source = Source::new(spec_path.to_string(), contents.clone());

    let (mut spec, parser_warnings) = parse_root(&contents).map_err(|err| {
        let span = err
            .span
            .and_then(|s| (!s.is_empty()).then(|| SourceSpan::from_span(s, &source)));
        StructuredError::parse(err.message.clone(), span)
    })?;
    let (merged_warnings, merged) =
        crate::modules::merge_root_declarations(&mut spec, &path, parser_warnings);
    let mut warnings: Vec<ParseWarning> = merged_warnings
        .iter()
        .map(|w| ParseWarning::from_spanned(w, &source))
        .collect();
    if let Err(message) = merged {
        return Err(FailedLoad {
            error: StructuredError::parse(message, None),
            warnings,
        });
    }
    warnings.extend(
        spec.unparsed_extended_definitions()
            .map(|unparsed| ParseWarning {
                message: unparsed.to_string(),
                span: None,
            }),
    );

    match configure(
        spec,
        &contents,
        &path,
        config_path,
        user_constants,
        liveness_engine,
        state_constraint,
    ) {
        Ok(configured) => {
            warnings.extend(configured.warnings.into_iter().map(|message| ParseWarning {
                message,
                span: None,
            }));
            Ok(LoadedSpec {
                spec: configured.spec,
                source,
                domains: configured.domains,
                spec_path: path,
                checker_config: configured.checker_config,
                warnings,
                unparsed_constraint: configured.unparsed_constraint,
            })
        }
        Err(error) => Err(FailedLoad { error, warnings }),
    }
}

/// Applies the cfg and the constants. A `state_constraint` that is the name of a
/// definition is a use of it like that of a cfg `CONSTRAINT`.
fn configure(
    mut spec: Spec,
    contents: &str,
    path: &Path,
    config_path: Option<&str>,
    user_constants: &BTreeMap<String, String>,
    liveness_engine: LivenessEngine,
    state_constraint: Option<&str>,
) -> Result<ConfiguredSpec, StructuredError> {
    let mut warnings = Vec::new();
    let mut domains = Env::new();
    let mut checker_config = CheckerConfig {
        spec_path: Some(path.to_path_buf()),
        quiet: true,
        liveness_engine,
        ..CheckerConfig::default()
    };

    let mut unparsed_constraint = None;
    let mut read_constraint = |spec: &Spec| {
        let read = parse_expr_about(state_constraint?, spec);
        read.map_err(|error| unparsed_constraint = Some(error)).ok()
    };
    let mut constraint;

    let cli_constants: Vec<(Arc<str>, crate::ast::Value)> = user_constants
        .iter()
        .map(|(name, value_str)| {
            let value = parse_constant_value(value_str).ok_or_else(|| {
                StructuredError::constant(format!(
                    "could not parse constant {}={:?}",
                    name, value_str
                ))
            })?;
            Ok::<_, StructuredError>((Arc::from(name.as_str()), value))
        })
        .collect::<Result<_, _>>()?;

    let auto_cfg = path.with_extension("cfg");
    let cfg_path: Option<PathBuf> = match config_path {
        Some(p) => Some(PathBuf::from(p)),
        None if auto_cfg.exists() => Some(auto_cfg),
        _ => None,
    };

    if let Some(cfg) = cfg_path {
        let cfg_contents = fs::read_to_string(&cfg).map_err(|e| {
            StructuredError::config(format!("failed to read cfg {}: {}", cfg.display(), e))
        })?;
        let mut cfg_parsed = parse_cfg(&cfg_contents)
            .map_err(|e| StructuredError::config(format!("cfg parse error: {}", e)))?;
        spec = override_operators(&cfg_parsed, spec, contents, Some(path), &cli_constants)
            .map_err(|e| StructuredError::config(format!("cfg apply error: {}", e)))?;
        constraint = read_constraint(&spec);
        if let Some(Expr::Var(name)) = &constraint
            && names_a_definition(&spec, name)
        {
            cfg_parsed
                .constraints
                .push(crate::ast::written_name(name).as_ref().into());
            constraint = None;
        }
        warnings = apply_config(
            &cfg_parsed,
            &mut spec,
            &mut domains,
            &mut checker_config,
            &cli_constants,
            &[],
            false,
        )
        .map_err(|e| StructuredError::config(format!("cfg apply error: {}", e)))?;
    } else {
        spec = override_operators_without_cfg(spec, contents, Some(path), &cli_constants)
            .map_err(|e| StructuredError::config(format!("constants: {}", e)))?;
        constraint = read_constraint(&spec);
        if let Some(Expr::Var(name)) = &constraint {
            leave_out_invariants(&mut spec, std::slice::from_ref(name));
        }
    }
    if let Some(expr) = constraint {
        checker_config.state_constraints.push(expr);
        checker_config.state_constraint_names.push(None);
    }

    for (name, value) in cli_constants {
        if !is_replaced_set(&spec, &name) {
            domains.insert(name, value);
        }
    }

    Ok(ConfiguredSpec {
        spec,
        domains,
        checker_config,
        warnings,
        unparsed_constraint,
    })
}

fn liveness_engine(input: Option<LivenessEngineInput>) -> LivenessEngine {
    match input {
        Some(LivenessEngineInput::Tableau) | None => LivenessEngine::Tableau,
        Some(LivenessEngineInput::Legacy) => LivenessEngine::Legacy,
    }
}

pub fn validate_spec(input: &ValidateSpecInput) -> ValidateSpecOutput {
    crate::modules::sharing_module_parses(|| validate_spec_of_one_check(input))
}

fn validate_spec_of_one_check(input: &ValidateSpecInput) -> ValidateSpecOutput {
    match prepare(
        &input.spec_path,
        input.config_path.as_deref(),
        &input.constants,
        liveness_engine(input.liveness_engine),
    ) {
        Ok(loaded) => {
            let spec_path = Path::new(&input.spec_path);
            let module_warnings: Vec<ParseWarning> =
                crate::modules::module_parse_errors(&loaded.spec, spec_path)
                    .into_iter()
                    .filter(|message| {
                        !loaded
                            .warnings
                            .iter()
                            .any(|warning| &warning.message == message)
                    })
                    .map(|message| ParseWarning {
                        message,
                        span: None,
                    })
                    .collect();
            let warnings: Vec<ParseWarning> =
                loaded.warnings.into_iter().chain(module_warnings).collect();
            match crate::checker::unimported_standard_operator(
                &loaded.spec,
                &loaded.spec.definitions,
                Some(spec_path),
            ) {
                Some(message) => ValidateSpecOutput::error(StructuredError::parse(message, None))
                    .with_warnings(warnings),
                None => match crate::checker::liveness_property_error(
                    &loaded.spec,
                    &loaded.domains,
                    &loaded.checker_config,
                ) {
                    Some(message) => ValidateSpecOutput::error(StructuredError::config(message))
                        .with_warnings(warnings),
                    None => ValidateSpecOutput::ok(
                        summarize_spec(&loaded.spec, &loaded.domains),
                        warnings,
                    ),
                },
            }
        }
        Err(failed) => ValidateSpecOutput::error(failed.error).with_warnings(failed.warnings),
    }
}

pub fn list_invariants(input: &ListInvariantsInput) -> ListInvariantsOutput {
    crate::modules::sharing_module_parses(|| list_invariants_of_one_check(input))
}

fn list_invariants_of_one_check(input: &ListInvariantsInput) -> ListInvariantsOutput {
    match prepare(
        &input.spec_path,
        input.config_path.as_deref(),
        &input.constants,
        liveness_engine(input.liveness_engine),
    ) {
        Ok(loaded) => ListInvariantsOutput::ok(invariant_summaries(&loaded.spec), loaded.warnings),
        Err(failed) => ListInvariantsOutput::error(failed.error).with_warnings(failed.warnings),
    }
}

pub fn replay_scenario(input: &ReplayScenarioInput) -> ReplayScenarioOutput {
    crate::modules::sharing_module_parses(|| replay_scenario_of_one_check(input))
}

fn replay_scenario_of_one_check(input: &ReplayScenarioInput) -> ReplayScenarioOutput {
    let loaded = match prepare(
        &input.spec_path,
        input.config_path.as_deref(),
        &input.constants,
        liveness_engine(input.liveness_engine),
    ) {
        Ok(loaded) => loaded,
        Err(failed) => return ReplayScenarioOutput::error(failed.error),
    };

    let scenario = match parse_scenario_for(&input.scenario, &loaded.spec) {
        Ok(s) => s,
        Err(msg) => return ReplayScenarioOutput::error(StructuredError::parse(msg, None)),
    };

    crate::eval::reset_tlc_state();
    let (env, defs) = match crate::checker::prepare_spec(
        &loaded.spec,
        &loaded.domains,
        !loaded.checker_config.allow_deadlock,
        Some(&loaded.spec_path),
        true,
    ) {
        Ok(prepared) => prepared,
        Err(error) => {
            return ReplayScenarioOutput::error(
                prepare_error_parts(error, &loaded.spec, &loaded.source).1,
            );
        }
    };
    match execute_scenario_with(&loaded.spec, &scenario, &env, &defs) {
        Ok(result) => scenario_result_to_output(result, &loaded.spec),
        Err(err) => {
            ReplayScenarioOutput::error(StructuredError::from_eval(&err, Some(&loaded.source)))
        }
    }
}

fn scenario_result_to_output(result: ScenarioResult, spec: &Spec) -> ReplayScenarioOutput {
    let trace: Vec<ScenarioTraceState> = result
        .states
        .iter()
        .enumerate()
        .map(|(idx, (_step, state, changes))| ScenarioTraceState {
            step_index: if idx == 0 { None } else { Some(idx - 1) },
            state: StateSnapshot::from_state(state, &spec.vars),
            changes: changes.clone(),
        })
        .collect();

    match result.failure {
        Some(failure) => ReplayScenarioOutput::failed(
            trace,
            ScenarioFailureInfo {
                step_index: failure.step_index,
                message: failure.message,
                available_actions: failure.available_actions,
            },
        ),
        None => ReplayScenarioOutput::ok(trace),
    }
}

pub fn check_spec(input: &CheckSpecInput) -> CheckSpecOutput {
    crate::modules::sharing_module_parses(|| check_spec_of_one_check(input))
}

fn check_spec_of_one_check(input: &CheckSpecInput) -> CheckSpecOutput {
    let mut loaded = match prepare_constrained(
        &input.spec_path,
        input.config_path.as_deref(),
        &input.constants,
        liveness_engine(input.liveness_engine),
        input.state_constraint.as_deref(),
    ) {
        Ok(loaded) => loaded,
        Err(failed) => {
            return CheckSpecOutput::new(CheckOutcome::Error {
                phase: error_phase_for(&failed.error.kind),
                error: failed.error,
                partial_stats: None,
            })
            .with_warnings(failed.warnings);
        }
    };

    loaded.checker_config.max_states = Some(input.max_states as usize);
    loaded.checker_config.max_depth = Some(input.max_depth as usize);
    loaded.checker_config.max_seconds = Some(input.max_seconds);
    if let Some(allow_deadlock) = input.allow_deadlock {
        loaded.checker_config.allow_deadlock = allow_deadlock;
    }
    if let Some(check_liveness) = input.check_liveness {
        loaded.checker_config.check_liveness = check_liveness;
    }
    if loaded.checker_config.check_liveness {
        let unread =
            crate::config::read_module_specifications(&mut loaded.spec, &loaded.checker_config);
        loaded
            .warnings
            .extend(unread.into_iter().map(|message| ParseWarning {
                message,
                span: None,
            }));
    }
    if input.symbolic_integers == Some(false) {
        loaded.warnings.push(ParseWarning {
            message: crate::config::BOUNDED_INTEGERS_WARNING.to_string(),
            span: None,
        });
    }
    loaded.checker_config.continue_on_violation = input.continue_on_violation;
    loaded.checker_config.count_properties = input
        .count_satisfying
        .iter()
        .map(|n| Arc::from(n.as_str()))
        .collect();
    if let Some(sym) = &input.symmetry {
        let sym_arc: Arc<str> = Arc::from(sym.as_str());
        if !loaded
            .checker_config
            .symmetric_constants
            .iter()
            .any(|s| s == &sym_arc)
        {
            loaded.checker_config.symmetric_constants.push(sym_arc);
        }
    }

    if let (Some(source), Some(error)) =
        (&input.state_constraint, loaded.unparsed_constraint.take())
    {
        let source = Source::new("<state_constraint>".to_string(), source.clone());
        let span = error
            .span
            .and_then(|s| (!s.is_empty()).then(|| SourceSpan::from_span(s, &source)));
        return CheckSpecOutput::new(CheckOutcome::Error {
            phase: ErrorPhase::Config,
            error: StructuredError::parse(
                format!("state_constraint parse error: {}", error.message),
                span,
            ),
            partial_stats: None,
        })
        .with_warnings(loaded.warnings);
    }

    let advisories = collect_advisories(input);
    let predicate_warning =
        crate::checker::unchecked_predicate_warning(&loaded.spec, &loaded.checker_config);

    let legacy_warning =
        crate::config::legacy_temporal_warning(&loaded.spec, loaded.checker_config.check_liveness);

    let result = check(&loaded.spec, &loaded.domains, &loaded.checker_config);
    let run_warnings = crate::eval::run_warnings();
    let no_behavior_warning = crate::checker::no_behavior_warning(&loaded.spec, &result);
    let outcome = map_check_result(result, &loaded.spec, &loaded.source);
    let mut warnings = loaded.warnings;
    for message in predicate_warning
        .into_iter()
        .chain(legacy_warning)
        .chain(run_warnings)
        .chain(no_behavior_warning)
    {
        warnings.push(ParseWarning {
            message,
            span: None,
        });
    }
    CheckSpecOutput::new(outcome)
        .with_advisories(advisories)
        .with_warnings(warnings)
}

fn collect_advisories(input: &CheckSpecInput) -> Vec<String> {
    let mut advisories = Vec::new();
    if input.max_depth > 100 {
        advisories.push(format!(
            "max_depth={} is high; most algorithmic bugs surface at depth < 50. \
             Consider shrinking unless you have evidence a deeper trace is needed.",
            input.max_depth
        ));
    }
    if input.max_states > 1_000_000 {
        advisories.push(format!(
            "max_states={} is large. Start with smaller constants and grow the budget on evidence \
             (states/sec from a small run × target wall-clock).",
            input.max_states
        ));
    }
    advisories
}

fn error_phase_for(kind: &super::schema::ErrorKind) -> ErrorPhase {
    use super::schema::ErrorKind;
    match kind {
        ErrorKind::Io => ErrorPhase::Io,
        ErrorKind::Parse => ErrorPhase::Parse,
        ErrorKind::Config => ErrorPhase::Config,
        ErrorKind::Constant => ErrorPhase::Constant,
        ErrorKind::Eval => ErrorPhase::Internal,
        ErrorKind::Internal => ErrorPhase::Internal,
    }
}

fn map_check_result(result: CheckResult, spec: &Spec, source: &Source) -> CheckOutcome {
    let partial_stats = result.stats_before_error().map(summarize_stats);
    match result {
        CheckResult::Ok(mut stats) => {
            if let Some(cex) = stats.violation_traces.first() {
                let (trace, actions) = counterexample_to_snapshots(cex, spec);
                return CheckOutcome::InvariantViolation {
                    invariant: invariant_name(spec, cex.violated_invariant),
                    trace,
                    actions,
                    properties_checked: properties_checked(&stats),
                    stats: summarize_stats(&stats),
                };
            }
            if !stats.property_violation_traces.is_empty() {
                let violation = stats.property_violation_traces.remove(0);
                return map_check_result(
                    CheckResult::PropertyViolation(violation, stats),
                    spec,
                    source,
                );
            }
            CheckOutcome::Ok {
                properties_checked: properties_checked(&stats),
                stats: summarize_stats(&stats),
            }
        }
        CheckResult::InvariantViolation(cex, stats) => {
            let invariant = invariant_name(spec, cex.violated_invariant);
            let (trace, actions) = counterexample_to_snapshots(&cex, spec);
            CheckOutcome::InvariantViolation {
                invariant,
                trace,
                actions,
                properties_checked: properties_checked(&stats),
                stats: summarize_stats(&stats),
            }
        }
        CheckResult::RefinementViolation(violation, stats) => {
            let where_ = if violation.at_init {
                "an initial state does not satisfy the abstract Init"
            } else {
                "a transition is neither an abstract Next step nor a stutter"
            };
            CheckOutcome::Error {
                phase: ErrorPhase::Init,
                error: StructuredError::internal(format!(
                    "refinement violation ({}!Spec): {}",
                    violation.alias, where_
                )),
                partial_stats: Some(summarize_stats(&stats)),
            }
        }
        CheckResult::PostconditionFailure(failure, stats) => CheckOutcome::PostconditionViolation {
            postcondition: failure.name.to_string(),
            error: failure
                .error
                .map(|error| StructuredError::from_eval(&error, Some(source))),
            properties_checked: properties_checked(&stats),
            stats: summarize_stats(&stats),
        },
        CheckResult::Deadlock(trace, actions, stats) => CheckOutcome::Deadlock {
            trace: trace
                .iter()
                .map(|s| StateSnapshot::from_state(s, &spec.vars))
                .collect(),
            actions: actions
                .into_iter()
                .map(|a| a.map(|s| s.to_string()))
                .collect(),
            stats: summarize_stats(&stats),
        },
        CheckResult::LivenessViolation(violation, stats) => {
            map_liveness_violation(violation, spec, stats)
        }
        CheckResult::PropertyViolation(violation, stats) => CheckOutcome::PropertyViolation {
            property: violation.property.to_string(),
            kind: match violation.kind {
                PropertyViolationKind::Init => PropertyViolationKindOutput::Init,
                PropertyViolationKind::Action => PropertyViolationKindOutput::Action,
            },
            trace: violation
                .trace
                .iter()
                .map(|s| StateSnapshot::from_state(s, &spec.vars))
                .collect(),
            actions: violation
                .actions
                .into_iter()
                .map(|a| a.map(|s| s.to_string()))
                .collect(),
            properties_checked: properties_checked(&stats),
            stats: summarize_stats(&stats),
        },
        CheckResult::MaxStatesExceeded { stats, .. } => CheckOutcome::LimitReached {
            limit: LimitKind::MaxStates,
            stats: summarize_stats(&stats),
        },
        CheckResult::MaxDepthExceeded { stats, .. } => CheckOutcome::LimitReached {
            limit: LimitKind::MaxDepth,
            stats: summarize_stats(&stats),
        },
        CheckResult::MaxTimeExceeded(stats) => CheckOutcome::LimitReached {
            limit: LimitKind::MaxSeconds,
            stats: summarize_stats(&stats),
        },
        CheckResult::InitError(err, _) => CheckOutcome::Error {
            phase: ErrorPhase::Init,
            error: StructuredError::from_eval(&err, Some(source)),
            partial_stats,
        },
        CheckResult::NextError(err, ..) => CheckOutcome::Error {
            phase: ErrorPhase::Next,
            error: StructuredError::from_eval(&err, Some(source)),
            partial_stats,
        },
        CheckResult::SuccessorError(check, err, ..) => {
            let mut error = StructuredError::from_eval(&err, Some(source));
            error.message = format!(
                "while evaluating {} on a successor: {}",
                check.description(),
                error.message
            );
            CheckOutcome::Error {
                phase: ErrorPhase::Next,
                error,
                partial_stats,
            }
        }
        CheckResult::InvariantError(err, ..) => CheckOutcome::Error {
            phase: ErrorPhase::Invariant,
            error: StructuredError::from_eval(&err, Some(source)),
            partial_stats,
        },
        CheckResult::LivenessError(liveness, stats) => {
            let mut error = StructuredError::from_eval(&liveness.error, Some(source));
            if let Some(property) = &liveness.property {
                error.message = format!("PROPERTY '{property}': {}", error.message);
            }
            CheckOutcome::Error {
                phase: ErrorPhase::Liveness,
                error,
                partial_stats: Some(summarize_stats(&stats)),
            }
        }
        CheckResult::NoInitialStates => CheckOutcome::Error {
            phase: ErrorPhase::Init,
            error: StructuredError::internal("no initial states found"),
            partial_stats: None,
        },
        CheckResult::PrepareError(err) => map_prepare_error(err, spec, source),
    }
}

fn map_liveness_violation(
    violation: LivenessViolation,
    spec: &Spec,
    stats: CheckStats,
) -> CheckOutcome {
    CheckOutcome::LivenessViolation {
        property: violation.property,
        prefix: violation
            .prefix
            .iter()
            .map(|s| StateSnapshot::from_state(s, &spec.vars))
            .collect(),
        cycle: violation
            .cycle
            .iter()
            .map(|s| StateSnapshot::from_state(s, &spec.vars))
            .collect(),
        stats: summarize_stats(&stats),
    }
}

fn map_prepare_error(err: PrepareSpecError, spec: &Spec, source: &Source) -> CheckOutcome {
    let (phase, error) = prepare_error_parts(err, spec, source);
    CheckOutcome::Error {
        phase,
        error,
        partial_stats: None,
    }
}

fn prepare_error_parts(
    err: PrepareSpecError,
    spec: &Spec,
    source: &Source,
) -> (ErrorPhase, StructuredError) {
    match err {
        PrepareSpecError::InstanceError(eval_err) => (
            ErrorPhase::Config,
            StructuredError::from_eval(&eval_err, Some(source)),
        ),
        PrepareSpecError::MissingConstants(names) => (
            ErrorPhase::Constant,
            StructuredError::constant(format!(
                "missing constants: {}",
                names
                    .iter()
                    .map(|n| n.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            )),
        ),
        PrepareSpecError::AssumeViolation(idx) => (
            ErrorPhase::Init,
            StructuredError::internal(format!("{} evaluated to FALSE", spec.describe_assume(idx))),
        ),
        PrepareSpecError::AssumeError(idx, eval_err) => {
            let mut err = StructuredError::from_eval(&eval_err, Some(source));
            err.message = format!("{}: {}", spec.describe_assume(idx), err.message);
            (ErrorPhase::Init, err)
        }
        PrepareSpecError::NonModelValueSymmetry(name, members) => (
            ErrorPhase::Init,
            StructuredError::internal(format!(
                "symmetry set '{}' must contain only model values, but has {}; \
                 symmetry reduction is sound only over uninterpreted, pairwise-distinct \
                 elements — make them model values in the cfg (CONSTANT S = {{a, b}}, \
                 or CONSTANT a = a) rather than numbers or strings",
                name,
                members.join(", "),
            )),
        ),
        PrepareSpecError::RefinementConfigError(message) => {
            (ErrorPhase::Config, StructuredError::internal(message))
        }
        PrepareSpecError::InvalidSymmetry(name, reason) => (
            ErrorPhase::Config,
            StructuredError::config(format!("SYMMETRY '{name}': {reason}")),
        ),
        PrepareSpecError::ModuleParse(message) => {
            (ErrorPhase::Parse, StructuredError::parse(message, None))
        }
        PrepareSpecError::LivenessProperty(message)
        | PrepareSpecError::ConstantSubstitution(message)
        | PrepareSpecError::FalseConstant(message) => {
            (ErrorPhase::Config, StructuredError::config(message))
        }
        PrepareSpecError::ConstantPostcondition(_) => (
            ErrorPhase::Config,
            StructuredError::config(err.describe(spec)),
        ),
        PrepareSpecError::MissingInit => (
            ErrorPhase::Init,
            StructuredError::from_eval(
                &EvalError::domain_error(MISSING_INIT_MESSAGE),
                Some(source),
            ),
        ),
    }
}

fn properties_checked(stats: &crate::checker::CheckStats) -> Vec<String> {
    stats
        .properties_checked
        .iter()
        .map(|name| name.to_string())
        .collect()
}

fn invariant_name(spec: &Spec, idx: usize) -> Option<String> {
    spec.invariant_names
        .get(idx)
        .and_then(|n| n.as_ref().map(|s| s.to_string()))
}

fn counterexample_to_snapshots(
    cex: &Counterexample,
    spec: &Spec,
) -> (Vec<StateSnapshot>, Vec<Option<String>>) {
    let trace = cex
        .trace
        .iter()
        .map(|s| StateSnapshot::from_state(s, &spec.vars))
        .collect();
    let actions = cex
        .actions
        .iter()
        .map(|a| a.as_ref().map(|s| s.to_string()))
        .collect();
    (trace, actions)
}

fn summarize_stats(stats: &CheckStats) -> CheckStatsSummary {
    let mut actions: Vec<ActionSummary> = stats
        .transitions_by_action
        .iter()
        .map(|(name, count)| ActionSummary {
            name: name.as_ref().map(|n| n.to_string()),
            transitions: *count as u64,
        })
        .collect();
    actions.sort_by_key(|a| std::cmp::Reverse(a.transitions));

    CheckStatsSummary {
        states_explored: stats.states_explored as u64,
        transitions: stats.transitions as u64,
        max_depth_reached: stats.max_depth_reached as u64,
        elapsed_secs: stats.elapsed_secs,
        actions,
        property_stats: stats
            .property_stats
            .iter()
            .map(summarize_property)
            .collect(),
        violation_count: if stats.violation_count == 0 {
            None
        } else {
            Some(stats.violation_count as u64)
        },
        violations: stats
            .violations_by_invariant
            .iter()
            .map(|(name, count)| ViolationSummary {
                name: name.as_ref().map(|n| n.to_string()),
                kind: ViolationKind::Invariant,
                count: *count as u64,
            })
            .chain(
                stats
                    .violations_by_property
                    .iter()
                    .map(|(name, count)| ViolationSummary {
                        name: Some(name.to_string()),
                        kind: ViolationKind::Action,
                        count: *count as u64,
                    }),
            )
            .collect(),
        postcondition_failure: stats
            .postcondition_failure
            .as_ref()
            .map(PostconditionFailure::describe),
    }
}

fn summarize_property(p: &PropertyStats) -> PropertySummary {
    PropertySummary {
        name: p.name.to_string(),
        satisfied: p.satisfied as u64,
        violated: p.violated as u64,
        errors: p.errors as u64,
    }
}

fn summarize_spec(spec: &Spec, domains: &Env) -> SpecSummary {
    let constants = spec
        .constants
        .iter()
        .map(|name| ConstantBinding {
            name: name.to_string(),
            value: domains.get(name).map(TlaValue::from_value),
        })
        .collect();
    SpecSummary {
        vars: spec.vars.iter().map(|v| v.to_string()).collect(),
        constants,
        invariants: invariant_summaries(spec),
        has_init: spec.init.is_some(),
        has_next: spec.next.is_some(),
        definition_count: spec
            .definitions
            .keys()
            .filter(|name| crate::config::is_declared_definition(name))
            .count(),
    }
}

fn invariant_summaries(spec: &Spec) -> Vec<InvariantSummary> {
    spec.invariant_names
        .iter()
        .map(|name| InvariantSummary {
            name: name.as_ref().map(|n| n.to_string()),
        })
        .collect()
}

fn manifest_dir(manifest_path: &str) -> PathBuf {
    Path::new(manifest_path)
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map(|p| p.to_path_buf())
        .unwrap_or_else(|| PathBuf::from("."))
}

fn variant_run_to_summary(run: &demo::VariantRun) -> VariantRunSummary {
    VariantRunSummary {
        variant: run.variant.clone(),
        passed: run.passed(),
        failure: run.failure.clone(),
        assertions: run
            .assertions
            .iter()
            .map(|a| AssertionSummary {
                expectation: a.raw.clone(),
                passed: a.passed,
                detail: a.detail.clone(),
            })
            .collect(),
        trace: run
            .trace
            .iter()
            .map(|t| DemoTraceState {
                label: t.label.clone(),
                changes: t.changes.clone(),
                state: StateSnapshot::from_state(&t.state, &run.vars),
            })
            .collect(),
    }
}

fn beat_report_to_summary(index: usize, report: &BeatReport) -> BeatSummary {
    BeatSummary {
        index,
        title: report.title.clone(),
        note: report.note.clone(),
        passed: report.passed(),
        runs: report.runs.iter().map(variant_run_to_summary).collect(),
    }
}

pub fn validate_demo(input: &ValidateDemoInput) -> ValidateDemoOutput {
    crate::intern::clear();
    let manifest = match Manifest::load(Path::new(&input.manifest_path)) {
        Ok(m) => m,
        Err(e) => {
            return ValidateDemoOutput {
                schema_version: SCHEMA_VERSION.to_string(),
                status: DemoStatus::Error,
                title: None,
                beats: Vec::new(),
                error: Some(StructuredError::config(e)),
            };
        }
    };

    let dir = manifest_dir(&input.manifest_path);
    let mut beats = Vec::new();
    let mut all_passed = true;
    let mut any_error = false;
    for (idx, beat) in manifest.beats.iter().enumerate() {
        let report = run_beat(&dir, &manifest, beat);
        all_passed &= report.passed();
        if report.runs.iter().any(|r| r.failure.is_some()) {
            any_error = true;
        }
        beats.push(beat_report_to_summary(idx, &report));
    }

    let status = if any_error {
        DemoStatus::Error
    } else if all_passed {
        DemoStatus::Passed
    } else {
        DemoStatus::Failed
    };

    ValidateDemoOutput {
        schema_version: SCHEMA_VERSION.to_string(),
        status,
        title: manifest.title.clone(),
        beats,
        error: None,
    }
}

pub fn append_beat(input: &AppendBeatInput) -> AppendBeatOutput {
    crate::intern::clear();
    let manifest_path = Path::new(&input.manifest_path);
    let mut manifest = match Manifest::load(manifest_path) {
        Ok(m) => m,
        Err(e) => {
            return AppendBeatOutput {
                schema_version: SCHEMA_VERSION.to_string(),
                status: DemoStatus::Error,
                written: false,
                beat: None,
                error: Some(StructuredError::config(e)),
            };
        }
    };

    let beat = Beat {
        title: input.title.clone(),
        variant: input.variant.clone(),
        compare: input.compare.clone(),
        scenario: input.scenario.clone(),
        replay: None,
        note: input.note.clone(),
        expect: input.expect.clone(),
        expect_per_variant: input.expect_per_variant.clone(),
    };

    manifest.beats.push(beat.clone());
    if let Err(e) = manifest.validate() {
        return AppendBeatOutput {
            schema_version: SCHEMA_VERSION.to_string(),
            status: DemoStatus::Error,
            written: false,
            beat: None,
            error: Some(StructuredError::config(e)),
        };
    }

    let dir = manifest_dir(&input.manifest_path);
    let report = run_beat(&dir, &manifest, &beat);
    let runnable = report.runs.iter().all(|r| r.failure.is_none());
    let summary = beat_report_to_summary(manifest.beats.len() - 1, &report);

    let mut written = false;
    if !input.validate_only && report.passed() {
        let serialized = match manifest.serialize_for(manifest_path) {
            Ok(s) => s,
            Err(e) => {
                return AppendBeatOutput {
                    schema_version: SCHEMA_VERSION.to_string(),
                    status: DemoStatus::Error,
                    written: false,
                    beat: Some(summary),
                    error: Some(StructuredError::config(e)),
                };
            }
        };
        if let Err(e) = fs::write(manifest_path, serialized) {
            return AppendBeatOutput {
                schema_version: SCHEMA_VERSION.to_string(),
                status: DemoStatus::Error,
                written: false,
                beat: Some(summary),
                error: Some(StructuredError::io(format!(
                    "failed to write manifest {}: {}",
                    input.manifest_path, e
                ))),
            };
        }
        written = true;
    }

    let status = if !runnable {
        DemoStatus::Error
    } else if report.passed() {
        DemoStatus::Passed
    } else {
        DemoStatus::Failed
    };

    AppendBeatOutput {
        schema_version: SCHEMA_VERSION.to_string(),
        status,
        written,
        beat: Some(summary),
        error: None,
    }
}

pub fn export_demo_doc(input: &ExportDemoDocInput) -> ExportDemoDocOutput {
    crate::intern::clear();
    let manifest = match Manifest::load(Path::new(&input.manifest_path)) {
        Ok(m) => m,
        Err(e) => {
            return ExportDemoDocOutput {
                schema_version: SCHEMA_VERSION.to_string(),
                status: DemoStatus::Error,
                written_path: None,
                error: Some(StructuredError::config(e)),
            };
        }
    };

    let dir = manifest_dir(&input.manifest_path);
    let (markdown, all_passed) = demo::render_doc(&dir, &manifest);

    match fs::write(&input.out_path, markdown) {
        Ok(()) => ExportDemoDocOutput {
            schema_version: SCHEMA_VERSION.to_string(),
            status: if all_passed {
                DemoStatus::Passed
            } else {
                DemoStatus::Failed
            },
            written_path: Some(input.out_path.clone()),
            error: None,
        },
        Err(e) => ExportDemoDocOutput {
            schema_version: SCHEMA_VERSION.to_string(),
            status: DemoStatus::Error,
            written_path: None,
            error: Some(StructuredError::io(format!(
                "failed to write doc {}: {}",
                input.out_path, e
            ))),
        },
    }
}

pub fn export_demo_html(input: &ExportDemoHtmlInput) -> ExportDemoHtmlOutput {
    crate::intern::clear();
    let manifest = match Manifest::load(Path::new(&input.manifest_path)) {
        Ok(m) => m,
        Err(e) => {
            return ExportDemoHtmlOutput {
                schema_version: SCHEMA_VERSION.to_string(),
                status: DemoStatus::Error,
                written_path: None,
                error: Some(StructuredError::config(e)),
            };
        }
    };

    let dir = manifest_dir(&input.manifest_path);
    let rendered = if input.explorable {
        demo::render_explorable(&dir, &manifest)
    } else {
        Ok(demo::render_html(&dir, &manifest))
    };
    let (html, all_passed) = match rendered {
        Ok(pair) => pair,
        Err(e) => {
            return ExportDemoHtmlOutput {
                schema_version: SCHEMA_VERSION.to_string(),
                status: DemoStatus::Error,
                written_path: None,
                error: Some(StructuredError::config(e)),
            };
        }
    };

    match fs::write(&input.out_path, html) {
        Ok(()) => ExportDemoHtmlOutput {
            schema_version: SCHEMA_VERSION.to_string(),
            status: if all_passed {
                DemoStatus::Passed
            } else {
                DemoStatus::Failed
            },
            written_path: Some(input.out_path.clone()),
            error: None,
        },
        Err(e) => ExportDemoHtmlOutput {
            schema_version: SCHEMA_VERSION.to_string(),
            status: DemoStatus::Error,
            written_path: None,
            error: Some(StructuredError::io(format!(
                "failed to write html {}: {}",
                input.out_path, e
            ))),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    fn write_spec(dir_name: &str, body: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(dir_name);
        let _ = std::fs::create_dir_all(&dir);
        let path = dir.join("Spec.tla");
        let mut f = std::fs::File::create(&path).expect("create spec");
        f.write_all(body.as_bytes()).expect("write spec");
        path
    }

    fn check_input(path: &std::path::Path) -> CheckSpecInput {
        CheckSpecInput {
            spec_path: path.to_string_lossy().into_owned(),
            max_states: 1000,
            max_depth: 100,
            max_seconds: 30,
            constants: BTreeMap::new(),
            symmetry: None,
            allow_deadlock: Some(true),
            check_liveness: None,
            symbolic_integers: None,
            count_satisfying: Vec::new(),
            continue_on_violation: false,
            state_constraint: None,
            liveness_engine: None,
            config_path: None,
        }
    }

    #[test]
    fn check_spec_fails_an_invariant_that_did_not_parse_and_not_an_unused_definition() {
        let dir_name = "tlc_test_check_spec_unparsed_definition";
        let spec = "---- MODULE Dropped ----\nVARIABLES x\nInit == x = 0\nNext == x' = x\nInvBad == IF x\nInvType == x = 0\nUnused == [a |-> ]\n====\n";
        let path = write_spec(dir_name, spec);
        let out = check_spec(&check_input(&path));
        let _ = std::fs::remove_dir_all(std::env::temp_dir().join(dir_name));
        assert!(
            out.warnings.iter().any(|w| w.message.contains("'InvBad'")),
            "{:?}",
            out.warnings
        );
        assert!(
            out.warnings.iter().any(|w| w.message.contains("'Unused'")),
            "{:?}",
            out.warnings
        );
        match &out.outcome {
            CheckOutcome::Error { error, .. } => assert!(
                error
                    .message
                    .starts_with("`InvBad` is defined, but its definition did not parse: line 6"),
                "{}",
                error.message
            ),
            other => panic!("the invariant InvBad must fail with its parse error: {other:?}"),
        }
    }

    #[test]
    fn check_spec_reports_violations_recorded_under_continue_on_violation() {
        let dir_name = "tlc_test_check_spec_continue_on_violation";
        let spec = "---- MODULE Cont ----\nEXTENDS Naturals\nVARIABLES x\nInit == x = 0\nNext == x' = (x + 1) % 3\nInvSafe == x < 2\n====\n";
        let path = write_spec(dir_name, spec);
        let input = CheckSpecInput {
            continue_on_violation: true,
            ..check_input(&path)
        };
        let out = check_spec(&input);
        let _ = std::fs::remove_dir_all(std::env::temp_dir().join(dir_name));
        match &out.outcome {
            CheckOutcome::InvariantViolation {
                invariant, trace, ..
            } => {
                assert_eq!(invariant.as_deref(), Some("InvSafe"));
                assert_eq!(trace.len(), 3);
            }
            other => panic!("the recorded violation of InvSafe must be reported: {other:?}"),
        }
    }

    #[test]
    fn check_spec_reports_property_violations_recorded_under_continue_on_violation() {
        let dir_name = "tlc_test_check_spec_continue_on_property_violation";
        let spec = "---- MODULE ContProp ----\nEXTENDS Naturals\nVARIABLES x\nInit == x = 0\nNext == x' = (x + 1) % 3\nStep == [][x' # 2]_x\nLive == []<>(x = 0)\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\n====\n";
        let path = write_spec(dir_name, spec);
        let mut cfg = std::fs::File::create(path.with_extension("cfg")).expect("create cfg");
        cfg.write_all(b"SPECIFICATION Spec\nPROPERTY Step Live\n")
            .expect("write cfg");
        let input = CheckSpecInput {
            continue_on_violation: true,
            ..check_input(&path)
        };
        let out = check_spec(&input);
        let _ = std::fs::remove_dir_all(std::env::temp_dir().join(dir_name));
        match &out.outcome {
            CheckOutcome::PropertyViolation {
                property,
                trace,
                properties_checked,
                ..
            } => {
                assert_eq!(property, "Step");
                assert_eq!(trace.len(), 3);
                assert_eq!(properties_checked, &vec!["Live".to_string()]);
            }
            other => panic!("the recorded violation of Step must be reported: {other:?}"),
        }
    }
}
