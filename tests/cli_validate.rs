use std::process::Command;

#[test]
fn validate_fails_on_a_definition_that_did_not_parse() {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .args(["U.tla", "--config", "U.cfg", "--validate"])
        .current_dir("test_cases/should_error/validate_unparsed")
        .output()
        .expect("tla runs");
    let stderr = String::from_utf8_lossy(&output.stderr);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        !output.status.success(),
        "stdout: {stdout}\nstderr: {stderr}"
    );
    assert!(
        stderr.contains("`Unused` is defined, but its definition did not parse: ulib.tla:6:14"),
        "stderr: {stderr}"
    );
    assert!(
        stdout.contains("Validation found issues"),
        "stdout: {stdout}"
    );
}
