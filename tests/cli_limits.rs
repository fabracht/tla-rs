use std::process::{Command, Output};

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
