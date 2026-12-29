use std::collections::BTreeMap;
use std::sync::Arc;

use serde::{Deserialize, Serialize};
use wasm_bindgen::prelude::*;

use crate::ast::{Env, Spec, State, Value};
use crate::checker::{
    CheckResult, CheckStats, CheckerConfig, PrepareSpecError, PropertyViolationKind, check,
    format_eval_error, format_trace, format_value,
};
use crate::config::{apply_config, override_operators, parse_cfg};
use crate::eval::{Definitions, eval, init_states, make_primed_names, next_states};
use crate::export::DotMode;
use crate::parser::{parse, parse_expr_about};
use crate::scenario::compute_changes;
use crate::trace_io::{json_to_state, state_to_json, value_to_json};

#[derive(Serialize, Deserialize, Default)]
struct WasmCheckOptions {
    constants: Option<BTreeMap<String, serde_json::Value>>,
    cfg_source: Option<String>,
    max_states: Option<usize>,
    max_depth: Option<usize>,
    allow_deadlock: Option<bool>,
    export_dot: Option<bool>,
    dot_mode: Option<String>,
}

#[derive(Serialize, Deserialize, Default)]
pub struct WasmCheckResult {
    pub success: bool,
    pub error_type: Option<String>,
    pub error_message: Option<String>,
    pub states_explored: usize,
    pub trace: Option<Vec<String>>,
    pub dot: Option<String>,
    pub warnings: Vec<String>,
}

impl WasmCheckResult {
    fn ok(stats: CheckStats, warnings: Vec<String>) -> Self {
        Self {
            success: true,
            error_type: None,
            error_message: None,
            states_explored: stats.states_explored,
            trace: None,
            dot: stats.dot_graph,
            warnings,
        }
    }

    fn err(error_type: &str, error_message: String, warnings: Vec<String>) -> Self {
        Self {
            success: false,
            error_type: Some(error_type.into()),
            error_message: Some(error_message),
            states_explored: 0,
            trace: None,
            dot: None,
            warnings,
        }
    }

    fn err_with_stats(
        error_type: &str,
        error_message: String,
        stats: CheckStats,
        trace: Option<Vec<String>>,
        warnings: Vec<String>,
    ) -> Self {
        Self {
            success: false,
            error_type: Some(error_type.into()),
            error_message: Some(error_message),
            states_explored: stats.states_explored,
            trace,
            dot: stats.dot_graph,
            warnings,
        }
    }

    fn err_with_trace(
        error_type: &str,
        error_message: String,
        trace: Vec<String>,
        dot: Option<String>,
        warnings: Vec<String>,
    ) -> Self {
        Self {
            success: false,
            error_type: Some(error_type.into()),
            error_message: Some(error_message),
            states_explored: 0,
            trace: Some(trace),
            dot,
            warnings,
        }
    }
}

/// The spec `source` defines, as the CLI reads a root module: one without
/// variables has no behavior.
fn parse_root(source: &str) -> crate::parser::Result<Spec> {
    let mut spec = parse(source)?;
    spec.forget_behavior_without_variables();
    Ok(spec)
}

struct WasmInputs {
    spec: Spec,
    domains: Env,
    config: CheckerConfig,
    warnings: Vec<String>,
}

#[wasm_bindgen]
pub fn check_spec(spec_source: &str, constants_json: &str) -> String {
    let spec = match parse_root(spec_source) {
        Ok(s) => s,
        Err(e) => return wasm_error("ParseError", format!("{e:?}")),
    };

    let mut domains = Env::new();
    apply_constants_json(&mut domains, constants_json);

    serde_json::to_string(&check_internal(WasmInputs {
        spec,
        domains,
        config: CheckerConfig::default(),
        warnings: Vec::new(),
    }))
    .unwrap_or_default()
}

#[wasm_bindgen]
pub fn check_spec_with_config(
    spec_source: &str,
    constants_json: &str,
    max_states: usize,
    max_depth: usize,
    allow_deadlock: bool,
    export_dot: bool,
) -> String {
    let spec = match parse_root(spec_source) {
        Ok(s) => s,
        Err(e) => return wasm_error("ParseError", format!("{e:?}")),
    };

    let mut domains = Env::new();
    apply_constants_json(&mut domains, constants_json);

    serde_json::to_string(&check_internal(WasmInputs {
        spec,
        domains,
        config: build_config(max_states, max_depth, allow_deadlock, export_dot),
        warnings: Vec::new(),
    }))
    .unwrap_or_default()
}

#[wasm_bindgen]
pub fn check_spec_with_cfg(
    spec_source: &str,
    cfg_source: &str,
    constants_json: &str,
    max_states: usize,
    max_depth: usize,
    allow_deadlock: bool,
    export_dot: bool,
) -> String {
    let spec = match parse_root(spec_source) {
        Ok(s) => s,
        Err(e) => return wasm_error("ParseError", format!("{e:?}")),
    };

    let cfg = match parse_cfg(cfg_source) {
        Ok(c) => c,
        Err(e) => return wasm_error("ConfigError", e),
    };

    let given_constants = constants_from_json(constants_json);
    let mut spec = match override_operators(&cfg, spec, spec_source, None, &given_constants) {
        Ok(spec) => spec,
        Err(e) => return wasm_error("ConfigError", e),
    };

    let mut domains = Env::new();
    let mut config = build_config(max_states, max_depth, allow_deadlock, export_dot);

    let warnings = match apply_config(
        &cfg,
        &mut spec,
        &mut domains,
        &mut config,
        &given_constants,
        &[],
        allow_deadlock,
    ) {
        Ok(w) => w,
        Err(e) => return wasm_error("ConfigError", e),
    };

    apply_constants_json(&mut domains, constants_json);

    serde_json::to_string(&check_internal(WasmInputs {
        spec,
        domains,
        config,
        warnings,
    }))
    .unwrap_or_default()
}

#[wasm_bindgen]
pub fn check_spec_with_options(spec_source: &str, options_json: &str) -> String {
    let options: WasmCheckOptions = match serde_json::from_str(options_json) {
        Ok(o) => o,
        Err(e) => return wasm_error("OptionsError", format!("Invalid options JSON: {e}")),
    };

    let mut spec = match parse_root(spec_source) {
        Ok(s) => s,
        Err(e) => return wasm_error("ParseError", format!("{e:?}")),
    };

    let mut domains = Env::new();
    let mut config = CheckerConfig::default();
    if let Some(v) = options.max_states {
        config.max_states = Some(v);
    }
    if let Some(v) = options.max_depth {
        config.max_depth = Some(v);
    }
    if let Some(v) = options.allow_deadlock {
        config.allow_deadlock = v;
    }
    if let Some(v) = options.export_dot {
        config.export_dot_string = v;
    }
    if let Some(ref mode_str) = options.dot_mode {
        match mode_str.parse::<DotMode>() {
            Ok(mode) => config.dot_mode = mode,
            Err(e) => return wasm_error("OptionsError", e),
        }
    }

    let mut warnings = Vec::new();
    if let Some(ref cfg_source) = options.cfg_source {
        let cfg = match parse_cfg(cfg_source) {
            Ok(c) => c,
            Err(e) => return wasm_error("ConfigError", e),
        };
        let option_constants: Vec<(Arc<str>, Value)> = options
            .constants
            .iter()
            .flatten()
            .map(|(name, value)| (Arc::from(name.as_str()), json_to_value(value.clone())))
            .collect();
        spec = match override_operators(&cfg, spec, spec_source, None, &option_constants) {
            Ok(spec) => spec,
            Err(e) => return wasm_error("ConfigError", e),
        };
        let cli_allow_deadlock = options.allow_deadlock.unwrap_or(false);
        match apply_config(
            &cfg,
            &mut spec,
            &mut domains,
            &mut config,
            &option_constants,
            &[],
            cli_allow_deadlock,
        ) {
            Ok(w) => warnings = w,
            Err(e) => return wasm_error("ConfigError", e),
        }
    }

    if let Some(constants) = options.constants {
        for (k, v) in constants {
            domains.insert(Arc::from(k), json_to_value(v));
        }
    }

    serde_json::to_string(&check_internal(WasmInputs {
        spec,
        domains,
        config,
        warnings,
    }))
    .unwrap_or_default()
}

fn check_internal(inputs: WasmInputs) -> WasmCheckResult {
    crate::intern::clear();
    let WasmInputs {
        spec,
        domains,
        config,
        mut warnings,
    } = inputs;
    let result = check(&spec, &domains, &config);
    warnings.extend(crate::eval::run_warnings());
    warnings.extend(crate::checker::no_behavior_warning(&spec, &result));
    result_to_wasm(result, &spec.vars, warnings)
}

fn constants_from_json(constants_json: &str) -> Vec<(Arc<str>, Value)> {
    let constants: BTreeMap<String, serde_json::Value> =
        serde_json::from_str(constants_json).unwrap_or_default();
    constants
        .into_iter()
        .map(|(name, value)| (Arc::from(name), json_to_value(value)))
        .collect()
}

fn apply_constants_json(domains: &mut Env, constants_json: &str) {
    for (name, value) in constants_from_json(constants_json) {
        domains.insert(name, value);
    }
}

fn wasm_error(error_type: &str, message: String) -> String {
    serde_json::to_string(&WasmCheckResult::err(error_type, message, Vec::new()))
        .unwrap_or_default()
}

fn json_to_value(v: serde_json::Value) -> Value {
    match v {
        serde_json::Value::Bool(b) => Value::Bool(b),
        serde_json::Value::Number(n) => Value::Int(n.as_i64().unwrap_or(0)),
        serde_json::Value::String(s) => Value::Str(Arc::from(s)),
        serde_json::Value::Array(arr) => {
            let set: std::collections::BTreeSet<Value> =
                arr.into_iter().map(json_to_value).collect();
            Value::set(set)
        }
        serde_json::Value::Object(obj) => {
            let rec: BTreeMap<Arc<str>, Value> = obj
                .into_iter()
                .map(|(k, v)| (Arc::from(k), json_to_value(v)))
                .collect();
            Value::record(rec)
        }
        serde_json::Value::Null => Value::Bool(false),
    }
}

fn build_config(
    max_states: usize,
    max_depth: usize,
    allow_deadlock: bool,
    export_dot: bool,
) -> CheckerConfig {
    CheckerConfig {
        max_states: Some(max_states),
        max_depth: Some(max_depth),
        allow_deadlock,
        export_dot_string: export_dot,
        ..Default::default()
    }
}

fn result_to_wasm(
    result: CheckResult,
    vars: &[Arc<str>],
    warnings: Vec<String>,
) -> WasmCheckResult {
    match result {
        CheckResult::Ok(stats) => WasmCheckResult::ok(stats, warnings),
        CheckResult::InvariantViolation(ce, stats) => WasmCheckResult::err_with_stats(
            "InvariantViolation",
            format!("Invariant {} violated", ce.violated_invariant),
            stats,
            Some(vec![format_trace(&ce.trace, vars)]),
            warnings,
        ),
        CheckResult::RefinementViolation(violation, stats) => WasmCheckResult::err_with_stats(
            "RefinementViolation",
            if violation.at_init {
                format!(
                    "Refinement violated: an initial state does not satisfy {}!Init",
                    violation.alias
                )
            } else {
                format!(
                    "Refinement violated: a transition is neither a {}!Next step nor a stutter",
                    violation.alias
                )
            },
            stats,
            Some(vec![format_trace(&violation.trace, vars)]),
            warnings,
        ),
        CheckResult::LivenessViolation(violation, stats) => WasmCheckResult::err_with_stats(
            "LivenessViolation",
            format!("Liveness property violated: {}", violation.property),
            stats,
            Some(vec![
                format_trace(&violation.prefix, vars),
                format_trace(&violation.cycle, vars),
            ]),
            warnings,
        ),
        CheckResult::PropertyViolation(violation, stats) => WasmCheckResult::err_with_stats(
            "PropertyViolation",
            match violation.kind {
                PropertyViolationKind::Init => format!(
                    "Property {} is violated by the initial state",
                    violation.property
                ),
                PropertyViolationKind::Action => {
                    format!("Action property {} is violated", violation.property)
                }
            },
            stats,
            Some(vec![format_trace(&violation.trace, vars)]),
            warnings,
        ),
        CheckResult::PostconditionFailure(failure, stats) => WasmCheckResult::err_with_stats(
            "PostconditionViolation",
            failure.describe(),
            stats,
            None,
            warnings,
        ),
        CheckResult::Deadlock(trace, _, stats) => WasmCheckResult::err_with_stats(
            "Deadlock",
            "Deadlock detected".into(),
            stats,
            Some(vec![format_trace(&trace, vars)]),
            warnings,
        ),
        CheckResult::InitError(e, _) => {
            WasmCheckResult::err("InitError", format_eval_error(&e), warnings)
        }
        CheckResult::NextError(e, trace, _, dot, _) => WasmCheckResult::err_with_trace(
            "NextError",
            format_eval_error(&e),
            vec![format_trace(&trace, vars)],
            dot,
            warnings,
        ),
        CheckResult::SuccessorError(check, e, trace, _, dot, _) => WasmCheckResult::err_with_trace(
            "SuccessorError",
            format!(
                "while evaluating {} on a successor: {}",
                check.description(),
                format_eval_error(&e)
            ),
            vec![format_trace(&trace, vars)],
            dot,
            warnings,
        ),
        CheckResult::InvariantError(e, trace, _, dot, ..) => WasmCheckResult::err_with_trace(
            "InvariantError",
            format_eval_error(&e),
            vec![format_trace(&trace, vars)],
            dot,
            warnings,
        ),
        CheckResult::LivenessError(error, stats) => WasmCheckResult::err_with_stats(
            "LivenessError",
            match &error.property {
                Some(property) => {
                    format!("PROPERTY '{property}': {}", format_eval_error(&error.error))
                }
                None => format_eval_error(&error.error),
            },
            stats,
            None,
            warnings,
        ),
        CheckResult::MaxStatesExceeded { stats, .. } => WasmCheckResult::err_with_stats(
            "MaxStatesExceeded",
            format!("Max states exceeded: {}", stats.states_explored),
            stats,
            None,
            warnings,
        ),
        CheckResult::MaxDepthExceeded { stats, .. } => WasmCheckResult::err_with_stats(
            "MaxDepthExceeded",
            format!("Max depth exceeded: {}", stats.max_depth_reached),
            stats,
            None,
            warnings,
        ),
        CheckResult::MaxTimeExceeded(stats) => WasmCheckResult::err_with_stats(
            "MaxTimeExceeded",
            format!("Max seconds exceeded: {:.3}s", stats.elapsed_secs),
            stats,
            None,
            warnings,
        ),
        CheckResult::NoInitialStates => WasmCheckResult::err(
            "NoInitialStates",
            "No initial states found".into(),
            warnings,
        ),
        CheckResult::PrepareError(PrepareSpecError::InstanceError(e)) => {
            WasmCheckResult::err("InstanceError", format_eval_error(&e), warnings)
        }
        CheckResult::PrepareError(PrepareSpecError::MissingConstants(missing)) => {
            WasmCheckResult::err(
                "MissingConstants",
                format!(
                    "Missing constants: {}",
                    missing
                        .iter()
                        .map(|s| s.as_ref())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                warnings,
            )
        }
        CheckResult::PrepareError(PrepareSpecError::AssumeViolation(idx)) => WasmCheckResult::err(
            "AssumeViolation",
            format!("Assume {} violated", idx),
            warnings,
        ),
        CheckResult::PrepareError(PrepareSpecError::AssumeError(idx, e)) => WasmCheckResult::err(
            "AssumeError",
            format!("Assume {} error: {}", idx, format_eval_error(&e)),
            warnings,
        ),
        CheckResult::PrepareError(PrepareSpecError::InvalidSymmetry(name, reason)) => {
            WasmCheckResult::err(
                "InvalidSymmetry",
                format!("SYMMETRY '{name}': {reason}"),
                warnings,
            )
        }
        CheckResult::PrepareError(PrepareSpecError::NonModelValueSymmetry(name, values)) => {
            WasmCheckResult::err(
                "NonModelValueSymmetry",
                format!(
                    "Symmetry set {} contains non-model values: {}",
                    name,
                    values.join(", ")
                ),
                warnings,
            )
        }
        CheckResult::PrepareError(PrepareSpecError::RefinementConfigError(message)) => {
            WasmCheckResult::err("RefinementConfigError", message, warnings)
        }
        CheckResult::PrepareError(PrepareSpecError::LivenessProperty(message)) => {
            WasmCheckResult::err("LivenessPropertyError", message, warnings)
        }
        CheckResult::PrepareError(
            PrepareSpecError::ConstantSubstitution(message)
            | PrepareSpecError::FalseConstant(message),
        ) => WasmCheckResult::err("ConfigError", message, warnings),
        CheckResult::PrepareError(PrepareSpecError::ConstantPostcondition(name)) => {
            WasmCheckResult::err(
                "ConfigError",
                format!("the postcondition {name} cannot be a constant"),
                warnings,
            )
        }
        CheckResult::PrepareError(PrepareSpecError::ModuleParse(message)) => {
            WasmCheckResult::err("ParseError", message, warnings)
        }
        CheckResult::PrepareError(PrepareSpecError::MissingInit) => WasmCheckResult::err(
            "InitError",
            crate::checker::MISSING_INIT_MESSAGE.to_string(),
            warnings,
        ),
    }
}

fn err_json(msg: &str) -> String {
    serde_json::json!({ "ok": false, "error": msg }).to_string()
}

fn prepare_explorer(
    spec_source: &str,
    cfg_source: &str,
    constants_json: &str,
) -> Result<(Spec, Env, Definitions), String> {
    crate::intern::clear();
    let mut spec = parse_root(spec_source).map_err(|e| format!("{e:?}"))?;

    let mut domains = Env::new();
    let mut config = CheckerConfig::default();
    if !cfg_source.trim().is_empty() {
        let cfg = parse_cfg(cfg_source)?;
        let given = constants_from_json(constants_json);
        spec = override_operators(&cfg, spec, spec_source, None, &given)?;
        apply_config(
            &cfg,
            &mut spec,
            &mut domains,
            &mut config,
            &given,
            &[],
            false,
        )?;
    }
    apply_constants_json(&mut domains, constants_json);

    #[cfg(target_arch = "wasm32")]
    let prepared = crate::checker::prepare_spec(&spec, &domains, !config.allow_deadlock);
    #[cfg(not(target_arch = "wasm32"))]
    let prepared =
        crate::checker::prepare_spec(&spec, &domains, !config.allow_deadlock, None, true);

    let (env, defs) = prepared.map_err(|e| e.describe(&spec))?;
    Ok((spec, env, defs))
}

fn state_payload(state: &State, vars: &[Arc<str>]) -> serde_json::Value {
    let mut display = serde_json::Map::new();
    for (i, var) in vars.iter().enumerate() {
        if let Some(val) = state.values.get(i) {
            display.insert(
                var.to_string(),
                serde_json::Value::String(format_value(val)),
            );
        }
    }
    serde_json::json!({
        "json": state_to_json(state, vars),
        "display": display,
    })
}

fn state_with_env(env: &Env, state: &State, vars: &[Arc<str>]) -> Env {
    let mut out = env.clone();
    for (i, var) in vars.iter().enumerate() {
        if let Some(val) = state.values.get(i) {
            out.insert(var.clone(), val.clone());
        }
    }
    out
}

#[wasm_bindgen]
pub fn explore_init(spec_source: &str, cfg_source: &str, constants_json: &str) -> String {
    let (spec, env, defs) = match prepare_explorer(spec_source, cfg_source, constants_json) {
        Ok(t) => t,
        Err(e) => return err_json(&e),
    };
    let Some(init) = &spec.init else {
        return err_json("spec has no Init");
    };
    let states = match init_states(init, &spec.vars, &env, &defs) {
        Ok(s) => s,
        Err(e) => return err_json(&format_eval_error(&e)),
    };
    let payloads: Vec<_> = states
        .iter()
        .map(|s| state_payload(s, &spec.vars))
        .collect();
    serde_json::json!({
        "ok": true,
        "vars": spec.vars.iter().map(|v| v.to_string()).collect::<Vec<_>>(),
        "states": payloads,
    })
    .to_string()
}

#[wasm_bindgen]
pub fn explore_next(
    spec_source: &str,
    cfg_source: &str,
    constants_json: &str,
    state_json: &str,
) -> String {
    let (spec, mut env, defs) = match prepare_explorer(spec_source, cfg_source, constants_json) {
        Ok(t) => t,
        Err(e) => return err_json(&e),
    };
    let Some(next) = &spec.next else {
        return err_json("spec has no Next");
    };
    let parsed: serde_json::Value = match serde_json::from_str(state_json) {
        Ok(v) => v,
        Err(e) => return err_json(&format!("invalid state JSON: {e}")),
    };
    let Some(current) = json_to_state(&parsed, &spec.vars) else {
        return err_json("could not parse state");
    };

    let primed = make_primed_names(&spec.vars);
    let transitions = match next_states(next, &current, &spec.vars, &primed, &mut env, &defs) {
        Ok(t) => t,
        Err(e) => return err_json(&format_eval_error(&e)),
    };

    let out: Vec<_> = transitions
        .iter()
        .map(|t| {
            serde_json::json!({
                "action": t.action.as_ref().map(|a| a.to_string()),
                "state": state_payload(&t.state, &spec.vars),
                "changes": compute_changes(&current, &t.state, &spec.vars),
            })
        })
        .collect();
    serde_json::json!({ "ok": true, "transitions": out }).to_string()
}

#[wasm_bindgen]
pub fn explore_eval(
    spec_source: &str,
    cfg_source: &str,
    constants_json: &str,
    state_json: &str,
    expr_source: &str,
) -> String {
    let (spec, env, defs) = match prepare_explorer(spec_source, cfg_source, constants_json) {
        Ok(t) => t,
        Err(e) => return err_json(&e),
    };
    let parsed: serde_json::Value = match serde_json::from_str(state_json) {
        Ok(v) => v,
        Err(e) => return err_json(&format!("invalid state JSON: {e}")),
    };
    let Some(current) = json_to_state(&parsed, &spec.vars) else {
        return err_json("could not parse state");
    };
    let expr = match parse_expr_about(expr_source, &spec) {
        Ok(e) => e,
        Err(e) => return err_json(&format!("parse error: {}", e.message)),
    };
    let mut eval_env = state_with_env(&env, &current, &spec.vars);
    match eval(&expr, &mut eval_env, &defs) {
        Ok(value) => serde_json::json!({
            "ok": true,
            "value": format_value(&value),
            "json": value_to_json(&value),
        })
        .to_string(),
        Err(e) => err_json(&format_eval_error(&e)),
    }
}

#[wasm_bindgen]
pub fn explore_invariants(
    spec_source: &str,
    cfg_source: &str,
    constants_json: &str,
    state_json: &str,
) -> String {
    let (spec, env, defs) = match prepare_explorer(spec_source, cfg_source, constants_json) {
        Ok(t) => t,
        Err(e) => return err_json(&e),
    };
    let parsed: serde_json::Value = match serde_json::from_str(state_json) {
        Ok(v) => v,
        Err(e) => return err_json(&format!("invalid state JSON: {e}")),
    };
    let Some(current) = json_to_state(&parsed, &spec.vars) else {
        return err_json("could not parse state");
    };

    let results: Vec<_> = spec
        .invariants
        .iter()
        .enumerate()
        .map(|(i, inv)| {
            let name = spec
                .invariant_names
                .get(i)
                .and_then(|n| n.as_ref())
                .map(|n| n.to_string())
                .unwrap_or_else(|| format!("Inv{i}"));
            let mut eval_env = state_with_env(&env, &current, &spec.vars);
            match eval(inv, &mut eval_env, &defs) {
                Ok(Value::Bool(b)) => serde_json::json!({ "name": name, "holds": b }),
                Ok(_) => {
                    serde_json::json!({ "name": name, "error": "invariant is not a boolean" })
                }
                Err(e) => serde_json::json!({ "name": name, "error": format_eval_error(&e) }),
            }
        })
        .collect();
    serde_json::json!({ "ok": true, "invariants": results }).to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    const COUNTER_SPEC: &str = "\
VARIABLES count

Init == count = 0

Next == \\/ (count < 3 /\\ count' = count + 1)
        \\/ (count = 3 /\\ count' = 0)

Inv == count >= 0 /\\ count <= 3
";

    const COUNTER_WITH_MAX_SPEC: &str = "\
CONSTANT MAX

VARIABLES count

Init == count = 0

Next == \\/ (count < MAX /\\ count' = count + 1)
        \\/ (count = MAX /\\ count' = 0)

Inv == count >= 0 /\\ count <= MAX
";

    fn parse_result(json: &str) -> WasmCheckResult {
        serde_json::from_str(json).expect("valid JSON result")
    }

    fn run(spec: &str, options: serde_json::Value) -> WasmCheckResult {
        parse_result(&check_spec_with_options(spec, &options.to_string()))
    }

    #[test]
    fn test_check_spec_basic() {
        let result = parse_result(&check_spec(COUNTER_SPEC, "{}"));
        assert!(result.success);
        assert!(result.states_explored > 0);
        assert!(result.error_type.is_none());
    }

    #[test]
    fn test_check_spec_with_options_constants() {
        let options = r#"{"constants": {"MAX": 5}}"#;
        let result = parse_result(&check_spec_with_options(COUNTER_WITH_MAX_SPEC, options));
        assert!(result.success);
        assert!(result.states_explored > 0);
    }

    #[test]
    fn test_check_spec_with_options_cfg_source() {
        let cfg = "CONSTANT MAX = 3\n";
        let options = serde_json::json!({ "cfg_source": cfg }).to_string();
        let result = parse_result(&check_spec_with_options(COUNTER_WITH_MAX_SPEC, &options));
        assert!(result.success);
        assert!(result.states_explored > 0);
    }

    #[test]
    fn test_cfg_constraint_is_no_invariant_by_its_name() {
        let spec = format!("{COUNTER_SPEC}\nInvLow == count < 2\n");
        let cfg = "INIT Init\nNEXT Next\nCONSTRAINT InvLow\n";
        let result = run(&spec, serde_json::json!({ "cfg_source": cfg }));
        assert!(result.success, "{:?}", result.error_message);
        assert_eq!(result.states_explored, 2);
    }

    #[test]
    fn test_options_constants_override_cfg() {
        let cfg = "CONSTANT MAX = 2\n";
        let options = serde_json::json!({
            "cfg_source": cfg,
            "constants": {"MAX": 5}
        })
        .to_string();
        let result_override =
            parse_result(&check_spec_with_options(COUNTER_WITH_MAX_SPEC, &options));
        assert!(result_override.success);

        let options_cfg_only = serde_json::json!({ "cfg_source": cfg }).to_string();
        let result_cfg = parse_result(&check_spec_with_options(
            COUNTER_WITH_MAX_SPEC,
            &options_cfg_only,
        ));
        assert!(result_cfg.success);

        assert!(
            result_override.states_explored > result_cfg.states_explored,
            "MAX=5 should produce more states than MAX=2"
        );
    }

    #[test]
    fn test_options_constant_for_a_definition_wins_over_the_cfg_value() {
        let spec = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nLimit == 3\nInit == x = 0\nNext == x < Limit /\\ x' = x + 1\n====\n";
        let options = serde_json::json!({
            "cfg_source": "INIT Init\nNEXT Next\nCONSTANT Limit = 1\n",
            "constants": {"Limit": 4},
            "allow_deadlock": true
        })
        .to_string();
        let result = parse_result(&check_spec_with_options(spec, &options));
        assert!(result.success);
        assert_eq!(result.states_explored, 5);
    }

    const LEVEL_SPEC: &str = "---- MODULE M ----\nEXTENDS Naturals, TLC\nCONSTANT c\nVARIABLE x\nInit == x = 0\nNext == x < 5 /\\ x' = x + 1\nD == TLCGet(\"level\")\nSmall == c < 3\nFair == Init /\\ [][Next]_x /\\ WF_x(Next)\nReaches == <>(x = c)\n====\n";

    const LEVEL_CFG: &str =
        "CONSTANT c <- D\nINIT Init\nNEXT Next\nINVARIANT Small\nCHECK_DEADLOCK FALSE\n";

    #[test]
    fn test_given_constant_wins_over_a_replacement_that_reads_the_search() {
        let property = "CONSTANT c <- D\nSPECIFICATION Fair\nPROPERTY Reaches\n";
        for (cfg, constants, is_kept, states) in [
            (LEVEL_CFG, "{}", false, 2),
            (LEVEL_CFG, r#"{"c": 1}"#, true, 6),
            (property, "{}", false, 0),
            (property, r#"{"c": 3}"#, true, 6),
        ] {
            let options = format!(
                r#"{{"cfg_source": {cfg:?}, "constants": {constants}, "allow_deadlock": true}}"#
            );
            for text in [
                check_spec_with_options(LEVEL_SPEC, &options),
                check_spec_with_cfg(LEVEL_SPEC, cfg, constants, 100, 100, true, false),
            ] {
                let result = parse_result(&text);
                assert_eq!(result.success, is_kept, "{cfg}{constants}: {text}");
                assert_eq!(result.states_explored, states, "{cfg}{constants}: {text}");
            }
        }
    }

    #[test]
    fn test_explorer_takes_a_given_constant_instead_of_its_replacement() {
        let spec = LEVEL_SPEC.replace("x < 5", "x < c");
        for constants in [r#"{"c": 1}"#, r#"{"c": 0}"#] {
            let (parsed, env, defs) =
                prepare_explorer(&spec, LEVEL_CFG, constants).expect("the spec is accepted");
            let given = constants_from_json(constants);
            assert_eq!(env.get(&Arc::from("c")), Some(&given[0].1), "{constants}");
            assert!(!defs.contains_key("c"), "{constants}");
            assert!(!parsed.definitions.contains_key("c"), "{constants}");
        }
    }

    #[test]
    fn test_check_spec_with_options_invalid_json() {
        let result = parse_result(&check_spec_with_options(COUNTER_SPEC, "not json"));
        assert!(!result.success);
        assert_eq!(result.error_type.as_deref(), Some("OptionsError"));
    }

    #[test]
    fn test_check_spec_with_options_export_dot() {
        let options = r#"{"export_dot": true}"#;
        let result = parse_result(&check_spec_with_options(COUNTER_SPEC, options));
        assert!(result.success);
        assert!(result.dot.is_some());
        let dot = result.dot.unwrap();
        assert!(dot.contains("digraph"));
    }

    #[test]
    fn test_invariant_violation() {
        let spec = "\
VARIABLES count

Init == count = 0

Next == count' = count + 1

Inv == count = 0
";
        let result = run(spec, serde_json::json!({"max_states": 10}));
        assert!(!result.success);
        assert_eq!(result.error_type.as_deref(), Some("InvariantViolation"));
        assert!(
            result
                .error_message
                .as_deref()
                .unwrap_or("")
                .contains("violated")
        );
    }

    #[test]
    fn test_deadlock() {
        let spec = "\
VARIABLES count

Init == count = 0

Next == count < 0 /\\ count' = count - 1
";
        let result = run(spec, serde_json::json!({}));
        assert!(!result.success);
        assert_eq!(result.error_type.as_deref(), Some("Deadlock"));
        assert!(
            result
                .error_message
                .as_deref()
                .unwrap_or("")
                .contains("Deadlock")
        );
    }

    #[test]
    fn test_init_error() {
        let spec = "\
VARIABLES x

Init == x = 0 /\\ (1 + TRUE) > 0

Next == x' = x
";
        let result = run(spec, serde_json::json!({}));
        assert!(!result.success);
        assert_eq!(result.error_type.as_deref(), Some("InitError"));
    }

    #[test]
    fn test_next_error() {
        let spec = "\
VARIABLES count

Init == count = 0

Next == count' = undefined_var
";
        let result = run(spec, serde_json::json!({}));
        assert!(!result.success);
        assert_eq!(result.error_type.as_deref(), Some("NextError"));
    }

    #[test]
    fn test_invariant_error() {
        let spec = "\
VARIABLES count

Init == count = 0

Next == count' = count + 1

Inv == undefined_var > 0
";
        let result = run(spec, serde_json::json!({"max_states": 10}));
        assert!(!result.success);
        assert_eq!(result.error_type.as_deref(), Some("InvariantError"));
    }

    #[test]
    fn test_max_states_exceeded() {
        let spec = "\
VARIABLES count

Init == count = 0

Next == \\/ (count < 1000 /\\ count' = count + 1)
        \\/ (count = 1000 /\\ count' = 0)
";
        let result = run(
            spec,
            serde_json::json!({"max_states": 5, "allow_deadlock": true}),
        );
        assert!(!result.success);
        assert_eq!(result.error_type.as_deref(), Some("MaxStatesExceeded"));
    }

    #[test]
    fn test_max_depth_exceeded() {
        let spec = "\
VARIABLES count

Init == count = 0

Next == count' = count + 1
";
        let result = run(
            spec,
            serde_json::json!({"max_depth": 2, "allow_deadlock": true}),
        );
        assert!(!result.success);
        assert_eq!(result.error_type.as_deref(), Some("MaxDepthExceeded"));
    }

    #[test]
    fn test_no_initial_states() {
        let spec = "\
VARIABLES x

Init == FALSE

Next == x' = x
";
        let result = run(spec, serde_json::json!({}));
        assert!(!result.success);
        assert_eq!(result.error_type.as_deref(), Some("NoInitialStates"));
    }

    #[test]
    fn test_missing_constants() {
        let spec = "\
CONSTANT MAX

VARIABLES count

Init == count = 0

Next == count' = (count + 1) % MAX
";
        let result = run(spec, serde_json::json!({}));
        assert!(!result.success);
        assert_eq!(result.error_type.as_deref(), Some("MissingConstants"));
        assert!(
            result
                .error_message
                .as_deref()
                .unwrap_or("")
                .contains("MAX")
        );
    }

    #[test]
    fn test_assume_violation() {
        let spec = "\
VARIABLES x

ASSUME 1 = 2

Init == x = 0

Next == x' = x
";
        let result = run(spec, serde_json::json!({}));
        assert!(!result.success);
        assert_eq!(result.error_type.as_deref(), Some("AssumeViolation"));
    }

    /// A module without variables has no behavior, so its `Init` found by name is
    /// not an initial predicate: the run passes with no state, as in TLC.
    #[test]
    fn test_module_without_variables_ignores_named_init() {
        let spec = "---- MODULE W ----\nInit == 1 = 2\nNext == TRUE\nASSUME TRUE\n====\n";
        let result = parse_result(&check_spec_with_cfg(
            spec, "", "{}", 1000, 100, false, false,
        ));
        assert!(result.success, "{:?}", result.error_message);
        assert_eq!(result.states_explored, 0);
    }

    #[test]
    fn test_assume_error() {
        let spec = "\
VARIABLES x

ASSUME undefined_const > 0

Init == x = 0

Next == x' = x
";
        let result = run(spec, serde_json::json!({}));
        assert!(!result.success);
        assert_eq!(result.error_type.as_deref(), Some("AssumeError"));
    }

    fn json(s: &str) -> serde_json::Value {
        serde_json::from_str(s).expect("valid json")
    }

    #[test]
    fn explore_init_returns_initial_state() {
        let out = json(&explore_init(COUNTER_SPEC, "", "{}"));
        assert_eq!(out["ok"], true, "{out}");
        assert_eq!(out["vars"], serde_json::json!(["count"]));
        assert_eq!(out["states"].as_array().unwrap().len(), 1);
        assert_eq!(out["states"][0]["json"]["count"], 0);
        assert_eq!(out["states"][0]["display"]["count"], "0");
    }

    /// The explorer evaluates the ASSUMEs with `TLCGet("config").deadlock` read
    /// from the cfg's `CHECK_DEADLOCK`, as TLC does.
    #[test]
    fn explore_init_reads_check_deadlock_in_tlcget_config() {
        let spec = "---- MODULE D ----\nEXTENDS TLC\nVARIABLE x\nASSUME TLCGet(\"config\").deadlock = FALSE\nInit == x = 0\nNext == x' = x\n====\n";
        let out = json(&explore_init(
            spec,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            "{}",
        ));
        assert_eq!(out["ok"], true, "{out}");
    }

    #[test]
    fn explore_next_lists_named_successors() {
        let out = json(&explore_next(COUNTER_SPEC, "", "{}", r#"{"count": 0}"#));
        assert_eq!(out["ok"], true, "{out}");
        let ts = out["transitions"].as_array().unwrap();
        assert!(ts.iter().any(|t| t["state"]["json"]["count"] == 1));
        assert!(ts.iter().any(|t| {
            t["changes"]
                .as_array()
                .unwrap()
                .iter()
                .any(|c| c.as_str().unwrap().contains("count"))
        }));
    }

    #[test]
    fn explore_eval_evaluates_against_state() {
        let out = json(&explore_eval(
            COUNTER_SPEC,
            "",
            "{}",
            r#"{"count": 2}"#,
            "count + 1",
        ));
        assert_eq!(out["ok"], true, "{out}");
        assert_eq!(out["value"], "3");
    }

    #[test]
    fn explore_eval_reports_parse_error() {
        let out = json(&explore_eval(
            COUNTER_SPEC,
            "",
            "{}",
            r#"{"count": 0}"#,
            "count +",
        ));
        assert_eq!(out["ok"], false);
        assert!(out["error"].as_str().unwrap().contains("parse error"));
    }

    #[test]
    fn explore_invariants_evaluates_at_state() {
        let holds = json(&explore_invariants(
            COUNTER_SPEC,
            "",
            "{}",
            r#"{"count": 2}"#,
        ));
        assert_eq!(holds["ok"], true, "{holds}");
        assert_eq!(holds["invariants"][0]["name"], "Inv");
        assert_eq!(holds["invariants"][0]["holds"], true);

        let fails = json(&explore_invariants(
            COUNTER_SPEC,
            "",
            "{}",
            r#"{"count": 9}"#,
        ));
        assert_eq!(fails["invariants"][0]["holds"], false);
    }

    #[test]
    fn explore_with_constants_cfg() {
        let out = json(&explore_init(
            COUNTER_WITH_MAX_SPEC,
            "CONSTANT MAX = 5\n",
            "{}",
        ));
        assert_eq!(out["ok"], true, "{out}");
        assert_eq!(out["states"][0]["json"]["count"], 0);
    }
}
