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
            .matches("`Unused` is defined, but its definition did not parse: ulib.tla:6:15")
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

fn validate_text(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("tla_cli_validate_{name}"));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = format!("{name}.tla");
    std::fs::write(dir.join(&file), text).expect("spec written");
    let output = validate(dir.to_str().expect("utf-8 temp dir"), &file);
    let _ = std::fs::remove_dir_all(&dir);
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn a_parse_warning_at_the_end_of_input_names_its_position() {
    let stderr = validate_text(
        "WarnEof",
        "---- MODULE WarnEof ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nBad == 1 +\n====\n",
    );
    assert!(
        stderr.contains("found end of input)\n    --> WarnEof.tla:6:5"),
        "stderr: {stderr}"
    );
}

#[test]
fn a_dropped_temporal_part_names_the_specification() {
    let stderr = validate_text(
        "WarnTemporal",
        "---- MODULE WarnTemporal ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x /\\ <<Next>>_x\n====\n",
    );
    assert!(
        stderr.contains("dropping\n    --> WarnTemporal.tla:5:1"),
        "stderr: {stderr}"
    );
}

fn validate_instanced_module_case(spec: &str, expected: &str) {
    let output = validate("test_cases/should_error/validate_instanced_modules", spec);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        !output.status.success(),
        "{spec}: stdout: {stdout}\nstderr: {stderr}"
    );
    assert_eq!(
        stderr.matches(expected).count(),
        1,
        "{spec}: stderr: {stderr}"
    );
}

const INNER_BAD: &str =
    "Parse error: `Bad` is defined, but its definition did not parse: inner.tla:3:12";

#[test]
fn validate_reports_a_module_reached_only_through_a_named_instance() {
    validate_instanced_module_case("Named.tla", INNER_BAD);
}

#[test]
fn validate_reports_a_module_instanced_by_an_extended_module() {
    validate_instanced_module_case("Nested.tla", INNER_BAD);
}

#[test]
fn validate_reports_a_module_reached_through_a_parameterized_instance() {
    validate_instanced_module_case("Param.tla", INNER_BAD);
}

#[test]
fn validate_reports_a_module_reached_through_a_let_instance() {
    validate_instanced_module_case("LetInstance.tla", INNER_BAD);
}

#[test]
fn validate_reports_an_extended_definition_the_root_redefines() {
    validate_instanced_module_case(
        "Redefined.tla",
        "Parse error: `Unused` is defined, but its definition did not parse: ulib.tla:4:15",
    );
}

#[test]
fn validate_reports_an_instanced_module_that_does_not_parse() {
    validate_instanced_module_case(
        "BrokenModule.tla",
        "Parse error: parse error in module broken: broken.tla:4:1",
    );
}

#[test]
fn validate_reports_unparsed_definitions_in_definition_order() {
    let output = validate("test_cases/should_error", "let_recursive_redeclared.tla");
    let stderr = String::from_utf8_lossy(&output.stderr);
    let position = |name: &str| {
        stderr
            .find(&format!(
                "`{name}` is defined, but its definition did not parse"
            ))
            .unwrap_or(usize::MAX)
    };
    assert!(
        position("DeclaredTwice") < position("DeclaredTwiceInOne"),
        "{stderr}"
    );
    assert!(position("DeclaredTwiceInOne") < usize::MAX, "{stderr}");
}

#[test]
fn validate_does_not_warn_about_an_infix_symbol_the_spec_extends() {
    let output = validate(
        "test_cases/should_pass/circ_and_ampersand",
        "ampersand_extends.tla",
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "stdout: {stdout}\nstderr: {stderr}"
    );
    assert!(
        !stderr.contains("Warning"),
        "`|` is defined by the extended AmpersandBase, so `Init` parses: {stderr}"
    );
}
