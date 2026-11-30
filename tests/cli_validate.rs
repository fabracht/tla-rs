use std::process::{Command, Output};

fn validate(dir: &str, spec: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_tla"))
        .args([spec, "--validate"])
        .current_dir(dir)
        .output()
        .expect("tla runs")
}

#[test]
fn validate_fails_on_a_definition_that_did_not_parse_and_names_it_once() {
    let output = validate("test_cases/should_error/validate_unparsed", "U.tla");
    let stderr = String::from_utf8_lossy(&output.stderr);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        !output.status.success(),
        "stdout: {stdout}\nstderr: {stderr}"
    );
    assert_eq!(
        stderr
            .matches("`Unused` is defined, but its definition did not parse: ulib.tla:6:14")
            .count(),
        1,
        "`Alias == Unused` shares the body, it is one error: {stderr}"
    );
    assert!(
        stdout.contains("Validation found issues"),
        "stdout: {stdout}"
    );
}

#[test]
fn validate_reports_a_definition_the_cfg_overrides() {
    let output = validate(
        "test_cases/should_error/validate_unparsed_override",
        "O.tla",
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "stderr: {stderr}");
    assert!(
        stderr.contains("Parse error: `Bad` is defined, but its definition did not parse"),
        "stderr: {stderr}"
    );
}

#[test]
fn validate_reports_a_finite_sets_operator_used_without_extends_finitesets() {
    let output = validate(
        "test_cases/should_error",
        "cardinality_without_finitesets.tla",
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "stderr: {stderr}");
    assert!(
        stderr.contains("Unknown operator `Cardinality`"),
        "stderr: {stderr}"
    );
}
