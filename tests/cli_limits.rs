use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const DIR: &str = "test_cases/cli_limits";

fn run(module: &str, extra: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(format!("{module}.tla"))
        .arg("--config")
        .arg(format!("{module}.cfg"))
        .args(extra)
        .current_dir(DIR)
        .output()
        .unwrap_or_else(|e| panic!("failed to run tla on {module}: {e}"))
}

fn report(module: &str, extra: &[&str]) -> serde_json::Value {
    let output = run(module, &[extra, &["--json"]].concat());
    let stdout = String::from_utf8_lossy(&output.stdout);
    serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("stdout of tla {module} {extra:?} is not JSON ({e}):\n{stdout}"))
}

#[test]
fn the_cli_limits_states_and_depth_only_when_asked() {
    let unbounded = report("DeepCounter", &[]);
    assert_eq!(unbounded["status"], "ok", "{unbounded}");
    assert_eq!(unbounded["stats"]["states_explored"], 151, "{unbounded}");
    assert_eq!(unbounded["stats"]["max_depth"], 151, "{unbounded}");

    let depth_limited = report("DeepCounter", &["--max-depth", "100"]);
    assert_eq!(
        depth_limited["status"], "max_depth_exceeded",
        "{depth_limited}"
    );

    let state_limited = report("DeepCounter", &["--max-states", "50"]);
    assert_eq!(
        state_limited["status"], "max_states_exceeded",
        "{state_limited}"
    );

    let quick = report("Wide", &["--quick"]);
    assert_eq!(quick["status"], "max_states_exceeded", "{quick}");
}

#[test]
fn the_cli_reports_no_state_limit_and_names_a_given_one() {
    let unbounded = run("DeepCounter", &[]);
    assert_eq!(unbounded.status.code(), Some(0));
    let stderr = String::from_utf8_lossy(&unbounded.stderr);
    assert!(
        stderr.contains("Starting exploration (no state limit)"),
        "{stderr}"
    );

    let limited = run("DeepCounter", &["--max-states", "50"]);
    let stdout = String::from_utf8_lossy(&limited.stdout);
    assert!(
        stdout.contains("State limit reached (50 states)"),
        "{stdout}"
    );
    assert!(
        stdout.contains("--max-states 100   Double the limit"),
        "{stdout}"
    );
}

fn run_bounded(module: &str, cfg: &str, extra: &[&str]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(format!("{module}.tla"))
        .arg("--config")
        .arg(format!("{cfg}.cfg"))
        .args(extra)
        .current_dir(DIR)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("failed to run tla on {module}: {e}"));
    let started = Instant::now();
    while child.try_wait().expect("tla is waitable").is_none() {
        if started.elapsed() > Duration::from_secs(20) {
            child.kill().expect("tla can be stopped");
            child.wait().expect("tla is waitable");
            panic!("tla on {cfg} {extra:?} ran past 20 s");
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    child.wait_with_output().expect("tla output is readable")
}

fn assert_symmetry_liveness_unchecked(module: &str, cfg: &str, reason: &str) {
    let output = run_bounded(module, cfg, &["-s", "P"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(255), "{stdout}\n{stderr}");
    assert!(
        stderr.contains("liveness under SYMMETRY was not checked") && stderr.contains(reason),
        "{stderr}"
    );
    assert!(!stdout.contains("Liveness property violated"), "{stdout}");
    assert!(!stdout.contains("No errors found"), "{stdout}");
}

#[test]
fn liveness_under_symmetry_without_a_state_limit_does_not_build_every_renaming() {
    assert_symmetry_liveness_unchecked(
        "SymGrow",
        "SymGrow",
        "the symmetry group (3628800 permutations) times the 11 representative states exceeds \
         the budget of 1000000 states",
    );
}

#[test]
fn liveness_on_representative_states_gives_no_verdict_where_it_would_report_a_false_violation() {
    assert_symmetry_liveness_unchecked(
        "Tok",
        "Tok10",
        "the symmetry group (3628800 permutations) times the 1 representative states exceeds \
         the budget of 1000000 states",
    );
}

#[test]
fn liveness_on_representative_states_gives_no_verdict_where_it_would_miss_a_violation() {
    assert_symmetry_liveness_unchecked(
        "TokOne",
        "TokOne",
        "the symmetry group (3628800 permutations)",
    );
}

#[test]
fn liveness_under_symmetry_within_the_budget_is_checked_on_the_expanded_graph() {
    let output = run_bounded("Tok", "Tok3", &["-s", "P"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(0), "{stdout}");
    assert!(stdout.contains("No errors found"), "{stdout}");
}
