#[cfg(feature = "dhat")]
#[global_allocator]
static ALLOC: dhat::Alloc = dhat::Alloc;

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;

use tla_checker::Source;
use tla_checker::ast::{Env, Spec, Value};
use tla_checker::checker::{
    CheckResult, CheckStats, CheckerConfig, LivenessEngine, MISSING_INIT_MESSAGE,
    PostconditionFailure, PrepareSpecError, PropertyStats, PropertyViolationKind, check,
    check_result_to_json, error_to_json, eval_error_to_diagnostic, format_eval_error,
    format_trace_with_actions, format_trace_with_diffs, format_value, no_behavior_warning,
    prepare_spec, unchecked_predicate_warning, value_to_json, write_counterexample_json,
    write_trace_json,
};
use tla_checker::config::{
    apply_config_checked, is_replaced_set, legacy_temporal_warning, override_operators,
    override_operators_without_cfg, parse_cfg, parse_constant_value, read_module_specifications,
    split_top_level, with_operator_value,
};
#[cfg(not(target_arch = "wasm32"))]
use tla_checker::demo::{Manifest, render_doc, render_explorable, render_html, run_beat};
use tla_checker::diagnostic::{ColorConfig, Diagnostic};
use tla_checker::exit_status::ExitStatus;
use tla_checker::export::DotMode;
#[cfg(not(target_arch = "wasm32"))]
use tla_checker::interactive::{run_interactive, run_interactive_replay, run_presentation};
use tla_checker::parser::parse_root;
use tla_checker::scenario::{execute_scenario_with, format_scenario_result, parse_scenario_for};

fn is_likely_subcommand(arg: &str) -> bool {
    ["check", "run", "verify", "parse", "lint", "test"].contains(&arg.to_lowercase().as_str())
}

#[cfg(not(target_arch = "wasm32"))]
fn loaded_manifest(path: &Path) -> Result<Manifest, Failure> {
    Manifest::load(path).map_err(Failure::labelled)
}

#[cfg(not(target_arch = "wasm32"))]
fn write_walkthrough(path: &Path, text: &str) -> Result<(), Failure> {
    fs::write(path, text)
        .map_err(|e| Failure::usage(format!("failed to write {}: {e}", path.display())))?;
    println!("wrote {}", path.display());
    Ok(())
}

#[cfg(not(target_arch = "wasm32"))]
fn run_present_validate(manifest_path: &Path) -> Result<ExitCode, Failure> {
    let manifest = loaded_manifest(manifest_path)?;
    let dir = manifest_path.parent().unwrap_or_else(|| Path::new("."));

    if let Some(title) = &manifest.title {
        println!("Demo: {}", title);
    }
    println!(
        "{} variant(s), {} beat(s)\n",
        manifest.variants.len(),
        manifest.beats.len()
    );

    let mut all_passed = true;
    for (idx, beat) in manifest.beats.iter().enumerate() {
        let report = run_beat(dir, &manifest, beat);
        let passed = report.passed();
        all_passed &= passed;
        let mark = if passed { "PASS" } else { "FAIL" };
        println!("[{}] beat {}: {}", mark, idx + 1, report.title);
        if let Some(note) = &report.note {
            println!("     {}", note);
        }
        for run in &report.runs {
            if let Some(failure) = &run.failure {
                println!("     {}: error — {}", run.variant, failure);
            }
            for assertion in &run.assertions {
                if assertion.passed {
                    println!("     {}  ok   {}", run.variant, assertion.raw);
                } else {
                    let detail = assertion.detail.as_deref().unwrap_or("failed");
                    println!("     {}  FAIL {} ({})", run.variant, assertion.raw, detail);
                }
            }
        }
        println!();
    }

    if all_passed {
        println!("all beats passed");
        Ok(ExitCode::SUCCESS)
    } else {
        println!("some beats failed");
        Ok(ExitCode::FAILURE)
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn run_present_export(manifest_path: &Path, out_path: &Path) -> Result<ExitCode, Failure> {
    let manifest = loaded_manifest(manifest_path)?;
    let dir = manifest_path.parent().unwrap_or_else(|| Path::new("."));
    let (markdown, all_passed) = render_doc(dir, &manifest);
    write_walkthrough(out_path, &markdown)?;
    note_failed_beats(all_passed);
    Ok(ExitCode::SUCCESS)
}

#[cfg(not(target_arch = "wasm32"))]
fn run_present_export_html(
    manifest_path: &Path,
    out_path: &Path,
    explorable: bool,
) -> Result<ExitCode, Failure> {
    let manifest = loaded_manifest(manifest_path)?;
    let dir = manifest_path.parent().unwrap_or_else(|| Path::new("."));
    let (html, all_passed) = match explorable {
        true => render_explorable(dir, &manifest).map_err(Failure::labelled)?,
        false => render_html(dir, &manifest),
    };
    write_walkthrough(out_path, &html)?;
    note_failed_beats(all_passed);
    Ok(ExitCode::SUCCESS)
}

#[cfg(not(target_arch = "wasm32"))]
fn note_failed_beats(all_passed: bool) {
    if !all_passed {
        eprintln!("note: some beats did not pass their expectations");
    }
}

fn format_value_short(val: &Value) -> String {
    match val {
        Value::Set(s) => {
            let elems: Vec<String> = s.iter().map(format_value_short).collect();
            format!("{{{}}}", elems.join(","))
        }
        other => format_value(other),
    }
}

fn extract_stats(result: &CheckResult) -> Option<&CheckStats> {
    match result {
        CheckResult::Ok(stats)
        | CheckResult::MaxStatesExceeded { stats, .. }
        | CheckResult::MaxDepthExceeded { stats, .. }
        | CheckResult::MaxTimeExceeded(stats)
        | CheckResult::LivenessError(_, stats) => Some(stats),
        CheckResult::InvariantViolation(_, stats) | CheckResult::LivenessViolation(_, stats) => {
            Some(stats)
        }
        CheckResult::Deadlock(_, _, stats)
        | CheckResult::PropertyViolation(_, stats)
        | CheckResult::RefinementViolation(_, stats)
        | CheckResult::PostconditionFailure(_, stats) => Some(stats),
        _ => None,
    }
}

/// What a run of a sweep found wrong, in a line for each: its row in the table shows
/// the statistics only.
fn sweep_failures(result: &CheckResult, spec: &Spec) -> Vec<String> {
    let violation = match result {
        CheckResult::InvariantViolation(counterexample, _) => {
            let name = spec
                .invariant_names
                .get(counterexample.violated_invariant)
                .and_then(|name| name.as_deref())
                .unwrap_or("(unnamed)");
            Some(format!("Invariant {name} is violated"))
        }
        CheckResult::PropertyViolation(violation, _) => {
            Some(format!("Property {} is violated", violation.property))
        }
        CheckResult::LivenessViolation(violation, _) => Some(format!(
            "Liveness property {} is violated",
            violation.property
        )),
        CheckResult::RefinementViolation(violation, _) => {
            Some(format!("The refinement of {} is violated", violation.alias))
        }
        CheckResult::Deadlock(..) => Some("Deadlock detected".to_string()),
        CheckResult::LivenessError(error, _) => Some(format!(
            "Checking liveness failed: {}",
            format_eval_error(&error.error)
        )),
        CheckResult::PostconditionFailure(failure, _) => Some(failure.describe()),
        CheckResult::InitError(error, _)
        | CheckResult::NextError(error, ..)
        | CheckResult::SuccessorError(_, error, ..)
        | CheckResult::InvariantError(error, ..) => {
            Some(format!("error: {}", format_eval_error(error)))
        }
        CheckResult::PrepareError(error) => Some(format!("error: {}", error.describe(spec))),
        CheckResult::NoInitialStates => Some("error: no initial states found".to_string()),
        CheckResult::Ok(_)
        | CheckResult::MaxStatesExceeded { .. }
        | CheckResult::MaxDepthExceeded { .. }
        | CheckResult::MaxTimeExceeded(_) => None,
    };
    let stats = extract_stats(result).or(result.violations_before_error());
    let counted = stats.into_iter().flat_map(|stats| {
        let invariants = stats.violations_by_invariant.iter().map(|(name, count)| {
            let name = name.as_deref().unwrap_or("(unnamed)");
            format!("Invariant {name} is violated {count} time(s)")
        });
        let properties = stats
            .violations_by_property
            .iter()
            .map(|(name, count)| format!("Property {name} is violated {count} time(s)"));
        invariants.chain(properties)
    });
    let postcondition = stats.and_then(|stats| stats.postcondition_failure.as_ref());
    violation
        .into_iter()
        .chain(counted)
        .chain(postcondition.map(PostconditionFailure::describe))
        .collect()
}

/// Whether a run of a sweep ended before it had checked every reachable state. A violation that
/// `--continue` goes on after is not its result.
fn ended_early(result: &CheckResult) -> bool {
    match result {
        CheckResult::Ok(_)
        | CheckResult::LivenessViolation(..)
        | CheckResult::LivenessError(..)
        | CheckResult::PostconditionFailure(..)
        | CheckResult::PrepareError(_)
        | CheckResult::NoInitialStates => false,
        CheckResult::InvariantViolation(..)
        | CheckResult::PropertyViolation(..)
        | CheckResult::RefinementViolation(..)
        | CheckResult::Deadlock(..)
        | CheckResult::MaxStatesExceeded { .. }
        | CheckResult::MaxDepthExceeded { .. }
        | CheckResult::MaxTimeExceeded(_)
        | CheckResult::InitError(..)
        | CheckResult::NextError(..)
        | CheckResult::SuccessorError(..)
        | CheckResult::InvariantError(..) => true,
    }
}

/// The JSON object of a sweep: what a run with `--json` prints, for each value.
fn sweep_to_json(sweep_name: &str, runs: &[SweepRun]) -> String {
    let runs: Vec<String> = runs
        .iter()
        .map(|run| {
            format!(
                r#"{{"value": {}, "result": {}}}"#,
                value_to_json(&run.value),
                check_result_to_json(&run.result, &run.spec)
            )
        })
        .collect();
    format!(
        r#"{{"constant": {}, "runs": [{}]}}"#,
        value_to_json(&Value::Str(sweep_name.into())),
        runs.join(", ")
    )
}

/// The check of a specification with one of the values of a sweep.
struct SweepRun {
    value: Value,
    label: String,
    spec: Spec,
    result: CheckResult,
}

impl SweepRun {
    fn found_something_wrong(&self) -> bool {
        extract_stats(&self.result).is_none_or(|stats| stats.violation_count > 0)
            || !sweep_failures(&self.result, &self.spec).is_empty()
    }
}

/// The part of a row of a sweep's table with the counts of `prop_names`.
fn counted_columns(stats: &CheckStats, prop_names: &[Arc<str>], width: usize) -> String {
    let column = |name: &Arc<str>| {
        let counted = stats.property_stats.iter().find(|p| p.name == *name);
        let text = counted
            .map(|p| (p.satisfied, p.satisfied + p.violated + p.errors))
            .filter(|(_, total)| *total > 0)
            .map_or("n/a".to_string(), |(satisfied, total)| {
                let percent = satisfied as f64 / total as f64 * 100.0;
                format!("{satisfied}/{total} ({percent:.1}%)")
            });
        format!(" | {text:>width$}")
    };
    prop_names.iter().map(column).collect()
}

fn print_more_states_hint(limit: usize, action: &str) {
    println!("To continue exploration:");
    println!("  --max-states {}   {action}", limit.saturating_mul(2));
}

fn run_sweep(
    spec: &Spec,
    base_domains: &Env,
    config: &CheckerConfig,
    sweep_name: &str,
    sweep_values: &[Value],
) -> ExitCode {
    let shows_table = !config.json_output;
    if shows_table {
        println!("Sweep: {} across {} values", sweep_name, sweep_values.len());
        println!();
    }

    let mut runs: Vec<SweepRun> = Vec::new();

    for val in sweep_values {
        let label = format_value_short(val);
        let mut domains = base_domains.clone();
        domains.insert(sweep_name.into(), val.clone());
        let spec = with_operator_value(spec, sweep_name, val);

        if shows_table {
            println!("  {}={} ...", sweep_name, label);
        }
        let result = check(&spec, &domains, config);
        for message in tla_checker::eval::run_warnings()
            .into_iter()
            .chain(no_behavior_warning(&spec, &result))
        {
            eprintln!("    Warning: {message}");
        }

        if shows_table {
            match extract_stats(&result) {
                Some(stats) => println!(
                    "    {} states, {} transitions, {:.1}s",
                    stats.states_explored, stats.transitions, stats.elapsed_secs
                ),
                None => println!("    error"),
            }
        }

        runs.push(SweepRun {
            value: val.clone(),
            label,
            spec,
            result,
        });
    }

    if shows_table {
        print_sweep_table(sweep_name, &runs, &config.count_properties);
    } else {
        println!("{}", sweep_to_json(sweep_name, &runs));
    }

    if runs.iter().any(SweepRun::found_something_wrong) {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn print_sweep_table(sweep_name: &str, runs: &[SweepRun], prop_names: &[Arc<str>]) {
    println!();

    let col_width = 14;
    let name_width = runs
        .iter()
        .map(|run| run.label.len())
        .max()
        .unwrap_or(5)
        .max(sweep_name.len())
        .max(5);

    print!("{:>width$}", sweep_name, width = name_width);
    print!(" | {:>w$}", "states", w = col_width);
    print!(" | {:>w$}", "transitions", w = col_width);
    print!(" | {:>w$}", "max_depth", w = col_width);
    print!(" | {:>w$}", "time", w = col_width);
    for prop in prop_names {
        print!(" | {:>w$}", prop.as_ref(), w = col_width);
    }
    println!();

    let separator_width = name_width
        + 3
        + col_width
        + 3
        + col_width
        + 3
        + col_width
        + 3
        + col_width
        + prop_names.len() * (3 + col_width);
    println!("{}", "-".repeat(separator_width));

    for run in runs {
        let SweepRun {
            label,
            spec,
            result,
            ..
        } = run;
        let counted_stats = extract_stats(result).or(result.stats_before_error());
        if let Some(stats) = extract_stats(result) {
            print!("{:>width$}", label, width = name_width);
            print!(" | {:>w$}", stats.states_explored, w = col_width);
            print!(" | {:>w$}", stats.transitions, w = col_width);
            print!(" | {:>w$}", stats.max_depth_reached, w = col_width);
            print!(" | {:>w$.3}s", stats.elapsed_secs, w = col_width - 1);
            println!("{}", counted_columns(stats, prop_names, col_width));
        } else {
            print!("{:>width$}", label, width = name_width);
            print!(" | {:>w$}", "ERROR", w = col_width);
            if let Some(stats) = counted_stats {
                let blank = format!(" | {:>w$}", "", w = col_width).repeat(3);
                print!("{blank}{}", counted_columns(stats, prop_names, col_width));
            }
            println!();
        }
        if let Some(stats) = counted_stats
            && ended_early(result)
        {
            println!(
                "  The search ended early: the row is about the {} state(s) checked until then",
                stats.states_explored
            );
        }
        let counted = counted_stats.map_or(&[][..], |stats| &stats.property_stats);
        for property in counted {
            if let Some(errors) = property.error_summary() {
                println!("  {}: {errors}", property.name);
            }
        }
        for failure in sweep_failures(result, spec) {
            println!("  {failure}");
        }
    }

    println!();
}

fn print_spec_header(spec_path: &str, spec: &Spec) {
    println!("Checking spec: {}", spec_path);
    if !spec.extends.is_empty() {
        println!(
            "  Extends: {}",
            spec.extends
                .iter()
                .map(|s| s.as_ref())
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
    match spec.vars.is_empty() {
        true => println!("  Variables: none"),
        false => println!(
            "  Variables: {}",
            spec.vars
                .iter()
                .map(|s| s.as_ref())
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
    if !spec.constants.is_empty() {
        println!(
            "  Constants: {}",
            spec.constants
                .iter()
                .map(|s| s.as_ref())
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
    println!("  Invariants: {}", spec.invariants.len());
    println!();
}

fn exit_with(status: ExitStatus) -> ExitCode {
    ExitCode::from(status.code())
}

/// A failure that ends the run before the check, or instead of it. `main` reports it on standard
/// error, and with `--json` as an object on standard output too.
struct Failure {
    status: ExitStatus,
    error: String,
    /// What standard error shows, which can say more than `error`.
    shown: String,
}

impl Failure {
    fn new(status: ExitStatus, error: impl Into<String>) -> Self {
        let error = error.into();
        Self {
            status,
            shown: error.clone(),
            error,
        }
    }

    fn usage(error: impl Into<String>) -> Self {
        Self::new(ExitStatus::Failure, error)
    }

    /// A failure that standard error shows after `error: `.
    fn labelled(error: String) -> Self {
        Self {
            shown: format!("error: {error}"),
            ..Self::usage(error)
        }
    }

    /// A wrong use that standard error shows with the notes and the help of `diagnostic`.
    fn described(diagnostic: Diagnostic) -> Self {
        Self {
            shown: diagnostic.render_simple(),
            ..Self::usage(diagnostic.message)
        }
    }

    fn with_hint(self, hint: impl std::fmt::Display) -> Self {
        Self {
            shown: format!("{}\n{hint}", self.shown),
            ..self
        }
    }

    /// An error in the text of the specification.
    fn in_spec(diagnostic: &Diagnostic, source: &Source, colors: &ColorConfig) -> Self {
        let message = &diagnostic.message;
        let error = match diagnostic.span {
            Some(span) => {
                let (line, column) = source.line_char_col(span.start);
                format!("line {line}, column {column}: {message}")
            }
            None => message.clone(),
        };
        Self {
            status: ExitStatus::ErrorSpecParse,
            error,
            shown: diagnostic.render_colored(source, colors),
        }
    }
}

/// The value at `i` of the option before it.
fn option_value<'a>(args: &'a [String], i: usize, missing: &str) -> Result<&'a str, Failure> {
    match args.get(i) {
        Some(value) if !value.starts_with('-') => Ok(value),
        _ => Err(Failure::usage(missing)),
    }
}

fn parsed<T: std::str::FromStr>(value: &str, invalid: &str) -> Result<T, Failure> {
    value.parse().map_err(|_| Failure::usage(invalid))
}

fn main() -> ExitCode {
    #[cfg(feature = "dhat")]
    let _profiler = dhat::Profiler::new_heap();

    let args: Vec<String> = env::args().collect();
    run(&args).unwrap_or_else(|failure| {
        eprintln!("{}", failure.shown);
        if args.iter().any(|arg| arg == "--json") {
            println!("{}", error_to_json(&failure.error));
        }
        exit_with(failure.status)
    })
}

fn run(args: &[String]) -> Result<ExitCode, Failure> {
    if args.len() < 2 {
        return Err(Failure::usage(format!(
            "Usage: {} <spec.tla> [--constant NAME=VALUE] [--symmetry NAME] [--max-states N] [--export-dot FILE] [--allow-deadlock] [--check-liveness] [--continue] [--count-satisfying NAME]",
            args[0]
        )));
    }

    let mut config = CheckerConfig {
        max_states: None,
        max_depth: None,
        ..CheckerConfig::default()
    };
    if std::env::var("TLA_ENGINE").ok().as_deref() == Some("inference") {
        config.use_inference_engine = true;
    }
    let mut spec_path = None;
    let mut constants: Vec<(Arc<str>, Value)> = Vec::new();
    let mut scenario_input: Option<String> = None;
    let mut validate_only = false;
    let mut list_invariants = false;
    let mut sweep: Option<(Arc<str>, Vec<Value>)> = None;
    let mut config_path: Option<PathBuf> = None;
    let mut cli_allow_deadlock = false;
    #[cfg(not(target_arch = "wasm32"))]
    let mut interactive_mode = false;
    #[cfg(not(target_arch = "wasm32"))]
    let mut save_counterexample_path: Option<PathBuf> = None;
    #[cfg(not(target_arch = "wasm32"))]
    let mut replay_path: Option<PathBuf> = None;
    #[cfg(not(target_arch = "wasm32"))]
    let mut present_path: Option<PathBuf> = None;
    #[cfg(not(target_arch = "wasm32"))]
    let mut export_md_path: Option<PathBuf> = None;
    #[cfg(not(target_arch = "wasm32"))]
    let mut export_html_path: Option<PathBuf> = None;
    #[cfg(not(target_arch = "wasm32"))]
    let mut explorable = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--constant" | "-c" => {
                i += 1;
                let arg = option_value(args, i, "--constant requires NAME=VALUE")?;
                if let Some(eq_pos) = arg.find('=') {
                    let name: Arc<str> = arg[..eq_pos].into();
                    let val_str = &arg[eq_pos + 1..];
                    match parse_constant_value(val_str) {
                        Some(val) => constants.push((name, val)),
                        None => {
                            let diag = Diagnostic::error(format!(
                                "invalid constant value `{}`",
                                val_str
                            ))
                            .with_help(
                                "supported formats: 42, TRUE, FALSE, \"hello\", {s1,s2}, <<1,2>>, [f |-> 1], a :> 1 @@ b :> 2",
                            )
                            .with_note(
                                "bare identifiers like s1 are treated as model values (strings)",
                            );
                            return Err(Failure::described(diag));
                        }
                    }
                } else {
                    return Err(Failure::usage("--constant requires NAME=VALUE format"));
                }
            }
            "--max-states" => {
                i += 1;
                let arg = option_value(args, i, "--max-states requires a value")?;
                config.max_states = Some(parsed(arg, "invalid value for --max-states")?);
            }
            "--max-depth" => {
                i += 1;
                let arg = option_value(args, i, "--max-depth requires a value")?;
                config.max_depth = Some(parsed(arg, "invalid value for --max-depth")?);
            }
            "--max-powerset" => {
                i += 1;
                let arg = option_value(args, i, "--max-powerset requires a value")?;
                config.max_powerset = parsed(arg, "invalid value for --max-powerset")?;
            }
            "--max-permutations" => {
                i += 1;
                let arg = option_value(args, i, "--max-permutations requires a value")?;
                config.max_permutations = parsed(arg, "invalid value for --max-permutations")?;
            }
            "--max-subbag" => {
                i += 1;
                let arg = option_value(args, i, "--max-subbag requires a value")?;
                config.max_subbag_copies = parsed(arg, "invalid value for --max-subbag")?;
            }
            "--symmetry" | "-s" => {
                i += 1;
                let arg = option_value(args, i, "--symmetry requires a constant name")?;
                let name: Arc<str> = arg.into();
                config.symmetric_constants.push(name);
            }
            #[cfg(not(target_arch = "wasm32"))]
            "--export-dot" => {
                i += 1;
                let arg = option_value(args, i, "--export-dot requires a filename")?;
                config.export_dot_path = Some(PathBuf::from(arg));
            }
            "--dot-mode" => {
                i += 1;
                let arg = option_value(
                    args,
                    i,
                    "--dot-mode requires a mode (full, trace, clean, choices)",
                )?;
                match arg.parse::<DotMode>() {
                    Ok(mode) => config.dot_mode = mode,
                    Err(e) => return Err(Failure::usage(e.to_string())),
                }
            }
            "--allow-deadlock" => {
                config.allow_deadlock = true;
                cli_allow_deadlock = true;
            }
            "--allow-unassigned-stutter" => {
                config.allow_unassigned_stutter = true;
            }
            "--symbolic-integers" => {}
            "--check-liveness" => {
                config.check_liveness = true;
            }
            "--liveness-engine" => {
                i += 1;
                let arg = option_value(args, i, "--liveness-engine requires legacy or tableau")?;
                match LivenessEngine::parse(arg) {
                    Some(engine) => config.liveness_engine = engine,
                    None => {
                        return Err(Failure::usage(format!(
                            "--liveness-engine expects legacy or tableau, got '{}'",
                            arg
                        )));
                    }
                }
            }
            "--check-refinement" => {
                i += 1;
                let arg = option_value(args, i, "--check-refinement requires an INSTANCE alias")?;
                config.check_refinement = Some(arg.into());
            }
            "--quick" | "-q" => {
                config.max_states = Some(10_000);
                config.quick_mode = true;
            }
            "--verbose" | "-v" => {
                config.verbosity = 2;
            }
            "-vv" => {
                config.verbosity = 3;
            }
            "--json" => {
                config.json_output = true;
            }
            "--continue" => {
                config.continue_on_violation = true;
            }
            "--count-satisfying" | "--count" => {
                i += 1;
                let arg = option_value(args, i, "--count-satisfying requires a definition name")?;
                config.count_properties.push(arg.into());
            }
            "--config" => {
                i += 1;
                let arg = option_value(args, i, "--config requires a path")?;
                config_path = Some(PathBuf::from(arg));
            }
            "--validate" => {
                validate_only = true;
            }
            "--list-invariants" => {
                list_invariants = true;
            }
            #[cfg(not(target_arch = "wasm32"))]
            "--trace-json" => {
                i += 1;
                let arg = option_value(args, i, "--trace-json requires a filename")?;
                config.trace_json_path = Some(PathBuf::from(arg));
            }
            "--scenario" => {
                i += 1;
                let arg = option_value(
                    args,
                    i,
                    "--scenario requires a scenario string or @filename",
                )?;
                if let Some(filename) = arg.strip_prefix('@') {
                    match fs::read_to_string(filename) {
                        Ok(content) => scenario_input = Some(content),
                        Err(e) => {
                            return Err(Failure::usage(format!(
                                "failed to read scenario file {}: {}",
                                filename, e
                            )));
                        }
                    }
                } else {
                    scenario_input = Some(arg.to_string());
                }
            }
            #[cfg(not(target_arch = "wasm32"))]
            "--present" => {
                i += 1;
                let arg = option_value(args, i, "--present requires a manifest file")?;
                present_path = Some(PathBuf::from(arg));
            }
            #[cfg(not(target_arch = "wasm32"))]
            "--export-md" => {
                i += 1;
                let arg = option_value(args, i, "--export-md requires an output file")?;
                export_md_path = Some(PathBuf::from(arg));
            }
            #[cfg(not(target_arch = "wasm32"))]
            "--export-html" => {
                i += 1;
                let arg = option_value(args, i, "--export-html requires an output file")?;
                export_html_path = Some(PathBuf::from(arg));
            }
            #[cfg(not(target_arch = "wasm32"))]
            "--explorable" => {
                explorable = true;
            }
            #[cfg(not(target_arch = "wasm32"))]
            "--interactive" | "-i" => {
                interactive_mode = true;
            }
            #[cfg(not(target_arch = "wasm32"))]
            "--save-counterexample" => {
                i += 1;
                let arg = option_value(args, i, "--save-counterexample requires a filename")?;
                save_counterexample_path = Some(PathBuf::from(arg));
            }
            #[cfg(not(target_arch = "wasm32"))]
            "--replay" => {
                i += 1;
                let arg = option_value(args, i, "--replay requires a counterexample JSON file")?;
                replay_path = Some(PathBuf::from(arg));
            }
            "--sweep" => {
                i += 1;
                let arg = option_value(args, i, "--sweep requires NAME=VAL1;VAL2;VAL3")?;
                if let Some(eq_pos) = arg.find('=') {
                    let name: Arc<str> = arg[..eq_pos].into();
                    let rest = &arg[eq_pos + 1..];
                    let parts = split_top_level(rest, ';');
                    if parts.len() < 2 {
                        return Err(Failure::usage(
                            "--sweep requires at least 2 values separated by semicolons",
                        ));
                    }
                    let mut values = Vec::new();
                    for part in &parts {
                        match parse_constant_value(part) {
                            Some(val) => values.push(val),
                            None => {
                                return Err(Failure::usage(format!(
                                    "invalid sweep value: {}",
                                    part
                                )));
                            }
                        }
                    }
                    sweep = Some((name, values));
                } else {
                    return Err(Failure::usage(
                        "--sweep requires NAME=VAL1;VAL2;VAL3 format",
                    ));
                }
            }
            "--version" | "-V" => {
                println!("tla {}", env!("CARGO_PKG_VERSION"));
                return Ok(ExitCode::SUCCESS);
            }
            "--help" | "-h" => {
                println!("tla - TLA+ model checker");
                println!();
                println!("Usage: {} <spec.tla> [options]", args[0]);
                println!();
                println!("Options:");
                println!("  --constant, -c NAME=VALUE  Set a constant value");
                println!(
                    "                             Formats: 3, TRUE, FALSE, \"str\", name, {{s1,s2}},"
                );
                println!("                             <<1,2>>, [f |-> 1], a :> 1 @@ b :> 2");
                println!(
                    "  --symmetry, -s NAME        Enable symmetry reduction for a set constant"
                );
                println!("                             e.g. --symmetry Serials (not a number)");
                println!(
                    "  --max-states N             Maximum states to explore (default: no limit)"
                );
                println!("  --max-depth N              Maximum trace depth (default: no limit)");
                println!(
                    "  --max-powerset N           Max set size for SUBSET enumeration (default: 20)"
                );
                println!(
                    "  --max-permutations N       Max set size for Permutations (default: 10)"
                );
                println!(
                    "  --max-subbag N             Max total copies for SubBag enumeration (default: 20)"
                );
                println!("  --export-dot FILE          Export state graph to DOT format");
                println!(
                    "  --dot-mode MODE            DOT mode: full, trace, clean (default), choices"
                );
                println!("  --trace-json FILE          Export counterexample trace to JSON format");
                println!(
                    "  --save-counterexample FILE Export counterexample with metadata for replay"
                );
                println!("  --replay FILE              Replay a counterexample interactively");
                println!("  --allow-deadlock           Allow states with no successors");
                println!(
                    "  --allow-unassigned-stutter Treat a variable an action leaves unassigned as UNCHANGED"
                );
                println!(
                    "  --symbolic-integers        No effect: Nat and Int are always infinite, enumerating them is an error"
                );
                println!("  --check-liveness           Check liveness and fairness properties");
                println!(
                    "  --liveness-engine <E>      tableau (default: any temporal property, as TLC) or legacy"
                );
                println!(
                    "  --check-refinement ALIAS   Verify Spec => ALIAS!Spec for an INSTANCE alias"
                );
                println!("  --quick, -q                Quick exploration (limit: 10,000 states)");
                println!("  --verbose, -v              Verbose output (show more details)");
                println!("  -vv                        Debug output (show all details)");
                println!("  --json                     Output results in JSON format");
                println!("  --continue                 Continue past invariant violations");
                println!("  --count-satisfying NAME    Count states satisfying a definition");
                println!("                             (can be specified multiple times)");
                println!("  --sweep NAME=V1;V2;V3     Sweep a constant across values and compare");
                println!(
                    "  --validate                 Parse and validate spec without model checking"
                );
                println!("  --list-invariants          Show detected invariants and exit");
                println!("  --config PATH              Load TLC-style cfg file (auto: Spec.cfg)");
                println!("  --scenario TEXT            Explore a specific scenario (or @file)");
                println!(
                    "  --present FILE             Run a demo manifest, .json or .toml (TUI; --validate for a report)"
                );
                println!(
                    "  --export-md FILE           With --present: write a Markdown walkthrough"
                );
                println!(
                    "  --export-html FILE         With --present: write a self-contained HTML walkthrough"
                );
                println!(
                    "  --explorable               With --export-html: embed the wasm engine for ad-hoc state exploration"
                );
                println!("  --interactive, -i          Interactive TUI exploration mode");
                println!("  --version, -V              Show version information");
                println!("  --help, -h                 Show this help");
                println!();
                println!("Scenario format:");
                println!("  step: <TLA+ expression>    Match transition where expression is TRUE");
                println!("  action: <Name>             Match transition produced by action Name");
                println!("  action: <Name>; <expr>     Match action Name where expression is TRUE");
                println!();
                println!("  Variables: unprimed = current state, primed = next state");
                println!();
                println!("  Examples:");
                println!("    step: x' > x                    # x increases");
                println!("    step: \"s1\" \\in active'          # s1 becomes active");
                println!("    step: pc'[\"p1\"] = \"critical\"    # p1 enters critical section");
                println!("    step: count' = count + 1        # count increments by 1");
                println!("    step: x' # x                    # x changes (any value)");
                println!("    action: Next                    # any transition of Next");
                println!("    action: Inc; x' > x             # Inc, with x increasing");
                return Ok(ExitCode::SUCCESS);
            }
            arg if arg.starts_with('-') => {
                return Err(Failure::usage(format!("unknown option: {arg}"))
                    .with_hint("Use --help for available options"));
            }
            path => {
                if spec_path.is_none() && is_likely_subcommand(path) {
                    let tla = &args[0];
                    return Err(Failure::labelled(format!(
                        "'{path}' looks like a subcommand, but tla doesn't use subcommands."
                    ))
                    .with_hint(format!(
                        "\nUsage: {tla} <spec.tla> [options]\n\nExample: {tla} yourspec.tla --max-states 10000\n         {tla} yourspec.tla --quick"
                    )));
                }
                spec_path = Some(path.to_string());
            }
        }
        i += 1;
    }

    let without_trace = [
        (sweep.is_some(), "--sweep"),
        (scenario_input.is_some(), "--scenario"),
        (validate_only, "--validate"),
        (list_invariants, "--list-invariants"),
        (interactive_mode, "--interactive"),
        (replay_path.is_some(), "--replay"),
        (present_path.is_some(), "--present"),
    ];
    let trace_paths = [&config.trace_json_path, &save_counterexample_path];
    if let Some((_, mode)) = without_trace.iter().find(|(is_given, _)| *is_given) {
        for path in trace_paths.into_iter().flatten() {
            eprintln!(
                "Note: {mode} exports no trace, {} is not written",
                path.display()
            );
        }
    }

    tla_checker::eval::set_use_inference_engine(config.use_inference_engine);
    tla_checker::eval::set_allow_unassigned_stutter(config.allow_unassigned_stutter);

    #[cfg(not(target_arch = "wasm32"))]
    if let Some(manifest_path) = present_path {
        if let Some(out) = export_html_path {
            return run_present_export_html(&manifest_path, &out, explorable);
        }
        if let Some(out) = export_md_path {
            return run_present_export(&manifest_path, &out);
        }
        if validate_only {
            return run_present_validate(&manifest_path);
        }
        return match run_presentation(&manifest_path) {
            Ok(()) => Ok(ExitCode::SUCCESS),
            Err(e) => Err(Failure::usage(format!("presentation error: {e}"))),
        };
    }

    let spec_path = spec_path.ok_or_else(|| Failure::usage("no spec file provided"))?;
    config.spec_path = Some(PathBuf::from(&spec_path));

    let input = fs::read_to_string(&spec_path).map_err(|e| {
        Failure::new(
            ExitStatus::ErrorSpecParse,
            format!("failed to read {}: {}", spec_path, e),
        )
    })?;

    let source = Source::new(spec_path.as_str(), input.as_str());
    let colors = ColorConfig::detect();

    let (mut spec, parse_warnings) = match parse_root(&input) {
        Ok(parsed) => parsed,
        Err(e) => {
            let mut diag = Diagnostic::error(&e.message);
            if let Some(span) = e.span {
                diag = diag.with_span(span);
            }
            if let Some(expected) = &e.expected
                && let Some(found) = &e.found
            {
                diag = diag.with_label(format!("expected {}, found {}", expected, found));
            }
            if let Some(help) = &e.help {
                diag = diag.with_help(help);
            }
            return Err(Failure::in_spec(&diag, &source, &colors));
        }
    };

    let module_parses = tla_checker::modules::SharedModuleParses::begin();
    let (warnings, merged) = tla_checker::modules::merge_root_declarations(
        &mut spec,
        Path::new(&spec_path),
        parse_warnings,
    );
    for warning in &warnings {
        eprintln!("  Warning: {}", warning.value);
        if warning.span != tla_checker::span::Span::default() {
            let (line, column) = source.line_char_col(warning.span.start);
            eprintln!("    --> {spec_path}:{line}:{column}");
        }
    }
    if let Err(message) = merged {
        return Err(Failure::in_spec(
            &Diagnostic::error(message),
            &source,
            &colors,
        ));
    }

    let unparsed_definitions: Vec<String> = if validate_only {
        spec.unparsed_definitions()
            .map(|unparsed| unparsed.to_string())
            .chain(tla_checker::modules::module_parse_errors(
                &spec,
                Path::new(&spec_path),
            ))
            .fold(Vec::new(), |mut reported, message| {
                if !reported.contains(&message) {
                    reported.push(message);
                }
                reported
            })
    } else {
        Vec::new()
    };

    let mut domains = Env::new();

    let cfg_path = config_path.or_else(|| {
        let candidate = Path::new(&spec_path).with_extension("cfg");
        if candidate.exists() {
            Some(candidate)
        } else {
            None
        }
    });

    if let Some((swept, _)) = &sweep
        && is_replaced_set(&spec, swept)
    {
        constants.retain(|(name, _)| name != swept);
    }
    let swept_first = sweep
        .iter()
        .filter(|(name, _)| spec.constants.contains(name) || matches!(name.as_ref(), "Nat" | "Int"))
        .filter_map(|(name, values)| Some((name.clone(), values.first()?.clone())));
    let given_constants: Vec<_> = constants.iter().cloned().chain(swept_first).collect();
    let mut override_constants: Vec<Arc<str>> = Vec::new();
    if let Some(ref cfg_file) = cfg_path {
        let cfg_input = fs::read_to_string(cfg_file).map_err(|e| {
            Failure::new(
                ExitStatus::ErrorConfigParse,
                format!("failed to read config {}: {}", cfg_file.display(), e),
            )
        })?;
        let mut tlc_cfg = parse_cfg(&cfg_input).map_err(|e| {
            Failure::new(
                ExitStatus::ErrorConfigParse,
                format!("error parsing {}: {}", cfg_file.display(), e),
            )
        })?;
        if let Some((swept, _)) = &sweep
            && is_replaced_set(&spec, swept)
        {
            tlc_cfg.constants.retain(|(name, _)| name != swept);
        }
        if let Some((swept, _)) = &sweep
            && (is_replaced_set(&spec, swept) || spec.constants.contains(swept))
        {
            tlc_cfg.substitutions.retain(|(name, _)| name != swept);
        }
        override_constants = tlc_cfg
            .substitutions
            .iter()
            .filter(|(name, target)| {
                !spec.constants.contains(name) && spec.constants.contains(target)
            })
            .map(|(_, target)| target.clone())
            .collect();
        spec = override_operators(
            &tlc_cfg,
            spec,
            &input,
            Some(Path::new(&spec_path)),
            &given_constants,
        )
        .map_err(|e| {
            Failure::new(
                ExitStatus::ErrorConfigParse,
                format!("error applying {}: {}", cfg_file.display(), e),
            )
        })?;
        let cli_symmetry = config.symmetric_constants.clone();
        match apply_config_checked(
            &tlc_cfg,
            &mut spec,
            &mut domains,
            &mut config,
            &constants,
            &cli_symmetry,
            cli_allow_deadlock,
        ) {
            Ok(warnings) => {
                for w in &warnings {
                    eprintln!("  Warning: {}", w);
                }
            }
            Err(e) => {
                return Err(Failure::new(
                    e.exit_status(),
                    format!("error applying {}: {}", cfg_file.display(), e),
                ));
            }
        }
        if config.verbosity >= 2 && !config.json_output {
            println!("  Config: {}", cfg_file.display());
        }
    } else {
        spec = override_operators_without_cfg(
            spec,
            &input,
            Some(Path::new(&spec_path)),
            &given_constants,
        )
        .map_err(|e| {
            Failure::new(
                ExitStatus::ErrorConfigParse,
                format!("error applying --constant: {e}"),
            )
        })?;
    }

    for (name, val) in &constants {
        if !is_replaced_set(&spec, name) {
            domains.insert(name.clone(), val.clone());
        }
    }

    if config.check_liveness {
        for warning in read_module_specifications(&mut spec, &config) {
            eprintln!("  Warning: {warning}");
        }
    }

    if list_invariants {
        println!("Invariants detected in {}:", spec_path);
        if spec.invariants.is_empty() {
            println!("  (none)");
        } else {
            for (i, name) in spec.invariant_names.iter().enumerate() {
                let name_str = name.as_ref().map(|n| n.as_ref()).unwrap_or("(unnamed)");
                println!("  {}: {}", i, name_str);
            }
        }
        return Ok(ExitCode::SUCCESS);
    }

    if validate_only {
        println!("Validating spec: {}", spec_path);
        println!();

        let mut config_issue = false;
        let mut parse_issue = false;

        if spec.vars.is_empty() {
            println!(
                "  Variables: none (a module without variables, checked as TLC checks one: its ASSUMEs and the cfg conditions it evaluates as constants)"
            );
        } else {
            println!("  Variables: {} declared", spec.vars.len());
        }

        let missing = spec.unassigned_constants(&domains);
        if !missing.is_empty() {
            eprintln!(
                "  Missing constants: {}",
                missing
                    .iter()
                    .map(|c| c.as_ref())
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            config_issue = true;
        } else if !spec.constants.is_empty() {
            println!("  Constants: {} provided", spec.constants.len());
        }

        println!("  Invariants: {} detected", spec.invariants.len());
        println!(
            "  Definitions: {} declared",
            spec.definitions
                .keys()
                .filter(|name| tla_checker::config::is_declared_definition(name))
                .count()
        );

        for unparsed in &unparsed_definitions {
            eprintln!("  Parse error: {unparsed}");
            parse_issue = true;
        }
        if let Some(message) =
            tla_checker::checker::unknown_operator(&spec, Some(Path::new(&spec_path)))
        {
            eprintln!("  Parse error: {message}");
            parse_issue = true;
        }

        if let Some(message) =
            tla_checker::checker::liveness_property_error(&spec, &domains, &config)
        {
            eprintln!("  Liveness property: {message}");
            config_issue = true;
        }

        if !spec.assumes.is_empty() {
            println!("  ASSUME expressions: {}", spec.assumes.len());
        }

        if parse_issue || config_issue {
            println!();
            println!("Validation found issues (see warnings above)");
            return Ok(exit_with(if parse_issue {
                ExitStatus::ErrorSpecParse
            } else {
                ExitStatus::ErrorConfigParse
            }));
        }

        println!();
        println!("Validation passed");
        return Ok(ExitCode::SUCCESS);
    }

    if (scenario_input.is_some() || replay_path.is_some() || interactive_mode)
        && !config.action_constraints.is_empty()
    {
        eprintln!(
            "  Warning: ACTION_CONSTRAINT is not applied in scenario, replay or interactive mode, ignoring"
        );
    }

    if let Some(scenario_text) = scenario_input {
        println!("Scenario exploration: {}", spec_path);
        println!();

        let scenario = parse_scenario_for(&scenario_text, &spec)
            .map_err(|e| Failure::usage(format!("error parsing scenario: {}", e)))?;

        println!("Scenario steps: {}", scenario.steps.len());
        for (i, step) in scenario.steps.iter().enumerate() {
            let step = tla_checker::config::with_target_names(&format!("{step:?}"));
            println!("  {}. {step}", i + 1);
        }
        println!();

        let (env, defs) = match prepare_spec(
            &spec,
            &domains,
            !config.allow_deadlock,
            Some(&PathBuf::from(&spec_path)),
            false,
        ) {
            Ok(prepared) => prepared,
            Err(error) => {
                return Err(Failure {
                    status: error.exit_status(),
                    error: error.describe(&spec),
                    shown: prepare_diagnostic(&error, &spec).render_colored(&source, &colors),
                });
            }
        };
        match execute_scenario_with(&spec, &scenario, &env, &defs) {
            Ok(result) => {
                let vars_of_interest: Vec<&str> = spec.vars.iter().map(|s| s.as_ref()).collect();
                println!(
                    "{}",
                    format_scenario_result(&result, &vars_of_interest, &spec.vars)
                );
                if result.failure.is_some() {
                    return Ok(ExitCode::FAILURE);
                }
                return Ok(ExitCode::SUCCESS);
            }
            Err(e) => {
                return Err(Failure::usage(format!(
                    "error executing scenario: {}",
                    format_eval_error(&e)
                )));
            }
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    if let Some(ref replay_file) = replay_path {
        match run_interactive_replay(
            &spec,
            &domains,
            !config.allow_deadlock,
            &spec_path,
            replay_file,
        ) {
            Ok(()) => return Ok(ExitCode::SUCCESS),
            Err(e) => return Err(Failure::usage(format!("replay mode error: {}", e))),
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    if interactive_mode {
        match run_interactive(&spec, &domains, !config.allow_deadlock, &spec_path) {
            Ok(()) => return Ok(ExitCode::SUCCESS),
            Err(e) => return Err(Failure::usage(format!("interactive mode error: {}", e))),
        }
    }

    if !config.json_output {
        print_spec_header(&spec_path, &spec);
    }

    if config.dot_mode != DotMode::default() && config.export_dot_path.is_none() {
        eprintln!("warning: --dot-mode has no effect without --export-dot");
    }

    if let Some((sweep_name, sweep_values)) = sweep {
        let is_operator = spec.definitions.contains_key(&sweep_name)
            || !matches!(sweep_name.as_ref(), "Nat" | "Int")
                && (is_replaced_set(&spec, &sweep_name)
                    || tla_checker::parser::builtin_arity(&sweep_name).is_some());
        if !spec.constants.contains(&sweep_name) && is_operator {
            return Err(Failure::usage(format!(
                "--sweep {sweep_name}: '{sweep_name}' is an operator, not a declared CONSTANT; a sweep varies a declared constant, `Nat` or `Int`"
            )));
        }
        if override_constants.contains(&sweep_name) {
            return Err(Failure::usage(format!(
                "--sweep {sweep_name}: the cfg replaces an operator by '{sweep_name}', whose value is fixed when the cfg is applied; run once per value with -c {sweep_name}=VALUE"
            )));
        }
        drop(module_parses);
        return Ok(run_sweep(
            &spec,
            &domains,
            &config,
            &sweep_name,
            &sweep_values,
        ));
    }

    if let Some(message) = unchecked_predicate_warning(&spec, &config) {
        eprintln!("Warning: {message}");
    }
    if let Some(message) = legacy_temporal_warning(&spec, config.check_liveness) {
        eprintln!("Warning: {message}");
    }

    let result = check(&spec, &domains, &config);
    drop(module_parses);
    for message in tla_checker::eval::run_warnings()
        .into_iter()
        .chain(no_behavior_warning(&spec, &result))
    {
        eprintln!("Warning: {message}");
    }

    #[cfg(feature = "profiling")]
    {
        println!();
        tla_checker::report_profiling_stats();
    }

    let status = result.exit_status(config.quick_mode);

    if config.json_output {
        println!("{}", check_result_to_json(&result, &spec));
    }
    #[cfg(not(target_arch = "wasm32"))]
    export_trace(
        &result,
        &config,
        save_counterexample_path.as_deref(),
        &spec_path,
        &spec,
    );
    if config.json_output {
        return Ok(exit_with(status));
    }

    let also_failed = extract_stats(&result)
        .and_then(|stats| stats.postcondition_failure.as_ref())
        .map(|failure| rendered_postcondition_failure(failure, &source, &colors));

    let counted_before_end = match &result {
        CheckResult::Ok(_) => Vec::new(),
        ended => extract_stats(ended)
            .or(ended.stats_before_error())
            .map(|stats| stats.property_stats.clone())
            .unwrap_or_default(),
    };

    if let Some(stats) = result.violations_before_error() {
        print_violations_before_end(stats);
        print_first_violation_traces(stats, &spec);
    }

    match result {
        CheckResult::PostconditionFailure(failure, stats) => {
            println!(
                "{}",
                rendered_postcondition_failure(&failure, &source, &colors)
            );
            println!();
            print_tlc_statistics(&stats);
            println!("  Reachable states: {}", stats.states_explored);
            println!("  Transitions: {}", stats.transitions);
            println!("  Max depth: {}", stats.max_depth_reached);
            println!("  Time: {:.3}s", stats.elapsed_secs);
        }
        CheckResult::Ok(stats) => {
            if stats.violation_count > 0 {
                println!(
                    "Model checking complete. {} violation(s) found across {} states.",
                    stats.violation_count, stats.states_explored
                );
                println!();
                print_violation_breakdown(&stats);
                print_first_violation_traces(&stats, &spec);
            } else {
                println!("Model checking complete. No errors found.");
            }
            println!();

            if !stats.properties_checked.is_empty() {
                let names: Vec<&str> = stats
                    .properties_checked
                    .iter()
                    .map(|n| n.as_ref())
                    .collect();
                println!("  Properties checked: {}", names.join(", "));
                println!();
            }

            print_property_statistics(&stats.property_stats, config.verbosity);

            print_tlc_statistics(&stats);
            println!("  Reachable states: {}", stats.states_explored);
            println!("  Transitions: {}", stats.transitions);
            println!("  Max depth: {}", stats.max_depth_reached);
            println!("  Time: {:.3}s", stats.elapsed_secs);
        }
        CheckResult::InvariantViolation(cex, stats) => {
            let inv_name = spec
                .invariant_names
                .get(cex.violated_invariant)
                .and_then(|n| n.as_ref())
                .map(|n| n.as_ref())
                .unwrap_or("(unnamed)");
            println!(
                "Invariant {} ({}) violated!",
                cex.violated_invariant, inv_name
            );
            println!();
            println!("Counterexample trace ({} states):", cex.trace.len());
            println!("  (* marks changed variables)");
            println!();
            print!(
                "{}",
                format_trace_with_actions(&cex.trace, &cex.actions, &spec.vars)
            );
            println!();
            if cex.trace.len() > 1 {
                print_tlc_statistics(&stats);
            }
            println!("  States explored: {}", stats.states_explored);
            println!("  Transitions: {}", stats.transitions);
            println!("  Time: {:.3}s", stats.elapsed_secs);
        }
        CheckResult::RefinementViolation(violation, stats) => {
            if violation.at_init {
                println!(
                    "Refinement violated: an initial state does not satisfy {}!Init",
                    violation.alias
                );
            } else {
                println!(
                    "Refinement violated: a transition is neither a {}!Next step nor a stutter",
                    violation.alias
                );
            }
            println!();
            println!("Counterexample trace ({} states):", violation.trace.len());
            println!("  (* marks changed variables)");
            println!();
            print!(
                "{}",
                format_trace_with_actions(&violation.trace, &violation.actions, &spec.vars)
            );
            println!();
            if !violation.at_init {
                print_tlc_statistics(&stats);
            }
            println!("  States explored: {}", stats.states_explored);
            println!("  Transitions: {}", stats.transitions);
            println!("  Time: {:.3}s", stats.elapsed_secs);
            if stats.violation_count > 0 {
                println!();
                print_violations_before_end(&stats);
            }
        }
        CheckResult::LivenessViolation(violation, stats) => {
            println!("Liveness property violated: {}", violation.property);
            println!();
            println!("Prefix trace ({} states):", violation.prefix.len());
            println!("  (* marks changed variables)");
            println!();
            print!("{}", format_trace_with_diffs(&violation.prefix, &spec.vars));
            println!();
            println!("Cycle ({} states):", violation.cycle.len());
            println!();
            print!("{}", format_trace_with_diffs(&violation.cycle, &spec.vars));
            println!();
            if !violation.fairness_info.is_empty() {
                println!("Fairness information:");
                for (info, satisfied) in &violation.fairness_info {
                    let status = if *satisfied { "satisfied" } else { "violated" };
                    println!("  {}: {}", info, status);
                }
                println!();
            }
            print_tlc_statistics(&stats);
            println!("  States explored: {}", stats.states_explored);
            println!("  Transitions: {}", stats.transitions);
            println!("  Time: {:.3}s", stats.elapsed_secs);
            if stats.violation_count > 0 {
                println!();
                print_violations_before_end(&stats);
            }
        }
        CheckResult::PropertyViolation(violation, stats) => {
            match violation.kind {
                PropertyViolationKind::Init => println!(
                    "Property {} is violated by the initial state",
                    violation.property
                ),
                PropertyViolationKind::Action => {
                    println!("Action property {} is violated", violation.property)
                }
            }
            println!();
            println!("Counterexample trace ({} states):", violation.trace.len());
            println!("  (* marks changed variables)");
            println!();
            print!(
                "{}",
                format_trace_with_actions(&violation.trace, &violation.actions, &spec.vars)
            );
            println!();
            if violation.kind == PropertyViolationKind::Action {
                print_tlc_statistics(&stats);
            }
            println!("  States explored: {}", stats.states_explored);
            println!("  Transitions: {}", stats.transitions);
            println!("  Time: {:.3}s", stats.elapsed_secs);
            if stats.violation_count > 0 {
                println!();
                print_violations_before_end(&stats);
            }
        }
        CheckResult::Deadlock(trace, actions, stats) => {
            println!("Deadlock detected!");
            println!();
            println!("Trace to deadlock state ({} states):", trace.len());
            println!("  (* marks changed variables)");
            println!();
            print!(
                "{}",
                format_trace_with_actions(&trace, &actions, &spec.vars)
            );
            println!();
            print_tlc_statistics(&stats);
            println!("  States explored: {}", stats.states_explored);
            println!("  Transitions: {}", stats.transitions);
            println!("  Time: {:.3}s", stats.elapsed_secs);
            println!();
            if stats.violation_count > 0 {
                print_violations_before_end(&stats);
            }
            println!("Use --allow-deadlock to suppress this error.");
        }
        CheckResult::InitError(e, _) => {
            let diag =
                eval_error_to_diagnostic(&e).with_note("error occurred while evaluating Init");
            eprintln!("{}", diag.render_colored(&source, &colors));
        }
        CheckResult::SuccessorError(check, e, trace, actions, ..) => {
            let diag = eval_error_to_diagnostic(&e).with_note(format!(
                "error occurred while evaluating {} on a successor of Next",
                check.description()
            ));
            eprintln!("{}", diag.render_colored(&source, &colors));
            eprintln!("Trace to the successor:");
            print!(
                "{}",
                format_trace_with_actions(&trace, &actions, &spec.vars)
            );
        }
        CheckResult::NextError(e, trace, actions, ..) => {
            let diag =
                eval_error_to_diagnostic(&e).with_note("error occurred while evaluating Next");
            eprintln!("{}", diag.render_colored(&source, &colors));
            eprintln!("State when error occurred:");
            print!(
                "{}",
                format_trace_with_actions(&trace, &actions, &spec.vars)
            );
        }
        CheckResult::InvariantError(e, trace, actions, ..) => {
            let diag =
                eval_error_to_diagnostic(&e).with_note("error occurred while evaluating invariant");
            eprintln!("{}", diag.render_colored(&source, &colors));
            eprintln!("State when error occurred:");
            print!(
                "{}",
                format_trace_with_actions(&trace, &actions, &spec.vars)
            );
        }
        CheckResult::LivenessError(error, stats) => {
            let note = match &error.property {
                Some(property) => {
                    format!("error occurred while checking liveness property {property}")
                }
                None => "error occurred while checking the fairness constraints for liveness"
                    .to_string(),
            };
            let diag = eval_error_to_diagnostic(&error.error).with_note(note);
            eprintln!("{}", diag.render_colored(&source, &colors));
            eprintln!(
                "The state search completed ({} states) before the error.",
                stats.states_explored
            );
            if stats.violation_count > 0 {
                println!();
                print_violations_before_end(&stats);
            }
        }
        CheckResult::MaxStatesExceeded { limit, stats } => {
            if config.quick_mode {
                println!("Quick mode: explored {} states", stats.states_explored);
                println!();
                println!("Summary of explored state space:");
                print_tlc_statistics(&stats);
                println!("  States explored: {}", stats.states_explored);
                println!("  Transitions: {}", stats.transitions);
                println!("  Max depth: {}", stats.max_depth_reached);
                println!("  Time: {:.3}s", stats.elapsed_secs);
                println!();
                print_violations_before_end(&stats);
                print_more_states_hint(limit, "Explore more states");
            } else {
                println!("State limit reached ({limit} states)");
                println!();
                println!("Summary of explored state space:");
                print_tlc_statistics(&stats);
                println!("  States explored: {}", stats.states_explored);
                println!("  Transitions: {}", stats.transitions);
                println!("  Max depth: {}", stats.max_depth_reached);
                println!("  Time: {:.3}s", stats.elapsed_secs);
                println!();
                print_violations_before_end(&stats);
                print_more_states_hint(limit, "Double the limit");
                println!();
                println!("To reduce state space:");
                println!(
                    "  --symmetry NAME      Enable symmetry reduction (e.g. --symmetry Serials)"
                );
            }
        }
        CheckResult::MaxDepthExceeded { limit, stats } => {
            println!("Depth limit exceeded ({limit} levels)");
            println!();
            print_tlc_statistics(&stats);
            println!("  States explored: {}", stats.states_explored);
            println!("  Transitions: {}", stats.transitions);
            println!("  Time: {:.3}s", stats.elapsed_secs);
            println!();
            if stats.violation_count > 0 {
                print_violations_before_end(&stats);
            }
            println!("Increase with --max-depth N");
        }
        CheckResult::MaxTimeExceeded(stats) => {
            println!("Time limit exceeded ({:.3}s)", stats.elapsed_secs);
            println!();
            print_tlc_statistics(&stats);
            println!("  States explored: {}", stats.states_explored);
            println!("  Transitions: {}", stats.transitions);
            println!("  Max depth reached: {}", stats.max_depth_reached);
            if stats.violation_count > 0 {
                println!();
                print_violations_before_end(&stats);
            }
        }
        CheckResult::NoInitialStates => {
            let mut diag = Diagnostic::error("no initial states found");
            if !spec.constants.is_empty() {
                let missing: Vec<_> = spec
                    .unassigned_constants(&domains)
                    .into_iter()
                    .map(|c| c.as_ref())
                    .collect();
                if !missing.is_empty() {
                    diag = diag.with_note(format!("missing constants: {}", missing.join(", ")));
                    let example: String = missing
                        .iter()
                        .map(|c| format!("--constant {}=VALUE", c))
                        .collect::<Vec<_>>()
                        .join(" ");
                    diag = diag.with_help(format!("provide values with {}", example));
                } else {
                    diag = diag.with_help(
                        "verify Init predicate can be satisfied, or check constant values",
                    );
                }
            } else {
                diag =
                    diag.with_help("verify Init predicate can be satisfied with the given domains");
            }
            eprintln!("{}", diag.render_colored(&source, &colors));
        }
        CheckResult::PrepareError(error) => {
            let diag = prepare_diagnostic(&error, &spec);
            eprintln!("{}", diag.render_colored(&source, &colors));
        }
    }
    if !counted_before_end.is_empty() {
        println!();
        print_property_statistics(&counted_before_end, config.verbosity);
    }
    if let Some(failure) = also_failed {
        println!();
        println!("{failure}");
    }
    Ok(exit_with(status))
}

fn rendered_postcondition_failure(
    failure: &PostconditionFailure,
    source: &Source,
    colors: &ColorConfig,
) -> String {
    match &failure.error {
        None => format!("{}.", failure.describe()),
        Some(error) => eval_error_to_diagnostic(error)
            .with_note(format!(
                "error occurred while evaluating postcondition {}",
                failure.name
            ))
            .render_colored(source, colors),
    }
}

fn print_tlc_statistics(stats: &CheckStats) {
    println!(
        "{} states generated, {} distinct states found, {} states left on queue.",
        stats.states_generated, stats.distinct_states, stats.states_left_on_queue
    );
}

fn print_violation_breakdown(stats: &CheckStats) {
    if !stats.violations_by_invariant.is_empty() {
        println!("  Violations by invariant:");
        for (name, count) in &stats.violations_by_invariant {
            let name_str = name.as_ref().map(|n| n.as_ref()).unwrap_or("(unnamed)");
            println!("    {}: {} violation(s)", name_str, count);
        }
        println!();
    }
    if !stats.violations_by_property.is_empty() {
        println!("  Violations by property:");
        for (name, count) in &stats.violations_by_property {
            println!("    {}: {} violation(s)", name, count);
        }
        println!();
    }
}

/// Writes the trace that `result` reports to the files of `--trace-json` and
/// `--save-counterexample`, or says that there is none. Under `--json` standard output holds the
/// report alone.
#[cfg(not(target_arch = "wasm32"))]
fn export_trace(
    result: &CheckResult,
    config: &CheckerConfig,
    counterexample_path: Option<&Path>,
    spec_path: &str,
    spec: &Spec,
) {
    let trace_path = config.trace_json_path.as_deref();
    let Some(trace) = result.reported_trace() else {
        for path in [trace_path, counterexample_path].into_iter().flatten() {
            eprintln!(
                "Note: the run has no trace, {} is not written",
                path.display()
            );
        }
        return;
    };
    let say = |message: String| match config.json_output {
        true => eprintln!("{message}"),
        false => println!("{message}"),
    };
    if let Some(path) = trace_path {
        match write_trace_json(path, &trace, &spec.vars) {
            Err(e) => eprintln!("failed to write trace JSON to {}: {e}", path.display()),
            Ok(()) if config.verbosity >= 2 => say(format!("Trace written to {}", path.display())),
            Ok(()) => {}
        }
    }
    if let Some(path) = counterexample_path {
        match write_counterexample_json(path, &trace, spec_path, spec) {
            Err(e) => eprintln!(
                "failed to write counterexample JSON to {}: {e}",
                path.display()
            ),
            Ok(()) => say(format!("Counterexample saved to {}", path.display())),
        }
    }
}

fn print_first_violation_traces(stats: &CheckStats, spec: &Spec) {
    if let Some(first) = stats.property_violation_traces.first() {
        println!(
            "  First property violation trace ({}, {} states):",
            first.property,
            first.trace.len()
        );
        println!();
        print!(
            "{}",
            format_trace_with_actions(&first.trace, &first.actions, &spec.vars)
        );
        println!();
    }
    if let Some(first) = stats.violation_traces.first() {
        let inv_name = spec
            .invariant_names
            .get(first.violated_invariant)
            .and_then(|n| n.as_ref())
            .map(|n| n.as_ref())
            .unwrap_or("(unnamed)");
        println!(
            "  First violation trace ({}, {} states):",
            inv_name,
            first.trace.len()
        );
        println!();
        print!(
            "{}",
            format_trace_with_actions(&first.trace, &first.actions, &spec.vars)
        );
        println!();
    }
}

/// How often the definitions of `--count-satisfying` hold in the states explored.
fn print_property_statistics(counted: &[PropertyStats], verbosity: u8) {
    if counted.is_empty() {
        return;
    }
    println!("Property statistics:");
    for p in counted {
        let total = p.satisfied + p.violated + p.errors;
        if total > 0 {
            let pct = p.satisfied as f64 / total as f64 * 100.0;
            println!(
                "  {}: {}/{} satisfied ({:.1}%)",
                p.name, p.satisfied, total, pct
            );
        } else {
            println!("  {}: no states evaluated", p.name);
        }
        if let Some(errors) = p.error_summary() {
            println!("  {}: {errors}", p.name);
        }

        if verbosity >= 2 && !p.depth_total.is_empty() {
            println!("  {} by depth:", p.name);
            for (&depth, &total) in &p.depth_total {
                let sat = p.depth_satisfied.get(&depth).copied().unwrap_or(0);
                let pct = if total > 0 {
                    sat as f64 / total as f64 * 100.0
                } else {
                    0.0
                };
                println!(
                    "    depth {:>3}: {:>6}/{:<6} ({:.1}%)",
                    depth, sat, total, pct
                );
            }
        }
    }
    println!();
}

fn print_violations_before_end(stats: &CheckStats) {
    if stats.violation_count == 0 {
        println!("  No invariant violations found in explored states.");
        println!();
        return;
    }
    println!(
        "  {} violation(s) found in explored states.",
        stats.violation_count
    );
    println!();
    print_violation_breakdown(stats);
}

fn prepare_diagnostic(error: &PrepareSpecError, spec: &Spec) -> Diagnostic {
    match error {
        PrepareSpecError::InstanceError(e) => {
            eval_error_to_diagnostic(e).with_note("error occurred while evaluating instance")
        }
        PrepareSpecError::MissingConstants(missing) => {
            let names: Vec<&str> = missing.iter().map(|c| c.as_ref()).collect();
            let example: String = names
                .iter()
                .map(|c| format!("--constant {}=VALUE", c))
                .collect::<Vec<_>>()
                .join(" ");
            Diagnostic::error(format!("missing constant values: {}", names.join(", ")))
                .with_help(format!("provide values with {}", example))
        }
        PrepareSpecError::AssumeViolation(idx) => {
            let assume = spec.describe_assume(*idx);
            Diagnostic::error("ASSUME constraint evaluated to FALSE")
                .with_note(format!(
                    "{assume} is not satisfied by current constant values"
                ))
                .with_help("check that --constant values satisfy all ASSUME constraints")
        }
        PrepareSpecError::AssumeError(idx, e) => {
            let assume = spec.describe_assume(*idx);
            eval_error_to_diagnostic(e)
                .with_note(format!("error occurred while evaluating {assume}"))
        }
        PrepareSpecError::InvalidSymmetry(name, reason) => {
            Diagnostic::error(format!("SYMMETRY '{name}': {reason}"))
        }
        PrepareSpecError::NonModelValueSymmetry(name, members) => Diagnostic::error(format!(
            "symmetry set '{}' contains values that are not model values",
            name
        ))
        .with_note(format!("not model values: {}", members.join(", ")))
        .with_help(
            "symmetry reduction is sound only over uninterpreted, pairwise-distinct \
                 elements; make them model values in the cfg (CONSTANT S = {a, b}, or \
                 CONSTANT a = a) rather than numbers or strings"
                .to_string(),
        ),
        PrepareSpecError::RefinementConfigError(message)
        | PrepareSpecError::ModuleParse(message)
        | PrepareSpecError::LivenessProperty(message)
        | PrepareSpecError::ConstantSubstitution(message)
        | PrepareSpecError::FalseConstant(message) => Diagnostic::error(message),
        PrepareSpecError::ConstantPostcondition(_) => Diagnostic::error(error.describe(spec)),
        PrepareSpecError::MissingInit => Diagnostic::error(MISSING_INIT_MESSAGE)
            .with_note("error occurred while evaluating Init"),
    }
}
