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

#[test]
fn validate_warns_on_a_constant_module_that_check_rejects() {
    let output = validate(
        "test_cases/should_error/constant_module_user_bags",
        "constant_module_user_bags.tla",
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success(),
        "the user's Bags.tla makes it a user module: stdout: {stdout}\nstderr: {stderr}"
    );
    assert!(stderr.contains("no VARIABLES declared"), "stderr: {stderr}");
}

#[test]
fn validate_accepts_a_constant_module_that_check_passes() {
    let output = validate(
        "test_cases/should_pass/constant_module",
        "constant_module.tla",
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "stdout: {stdout}");
    assert!(
        stdout.contains("Variables: none (a constant module, checked by its ASSUMEs)"),
        "stdout: {stdout}"
    );
}

#[test]
fn a_parse_warning_names_its_file_line_and_column() {
    let output = validate("test_cases/should_error", "definition_parse_error.tla");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains(
            "failed to parse operator 'Bad': unexpected `|->` (expected `]`, found `|->`)\n    --> definition_parse_error.tla:5:13"
        ),
        "stderr: {stderr}"
    );
    assert!(!stderr.contains("at offset"), "stderr: {stderr}");
}
