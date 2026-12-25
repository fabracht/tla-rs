use std::process::Command;

#[test]
fn sweep_rejects_a_constant_that_a_cfg_override_replaces_an_operator_by() {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .args(["constant_override_sweep.tla", "--sweep", "N=2;3"])
        .current_dir("test_cases/should_error/constant_override_sweep")
        .output()
        .expect("tla runs");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "stderr: {stderr}");
    assert!(
        stderr.contains("whose value is fixed when the cfg is applied"),
        "stderr: {stderr}"
    );
}

/// Each value of a sweep whose run cannot be checked shows its error.
#[test]
fn a_sweep_shows_the_error_of_each_value() {
    let cfg = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("sweep_errors.cfg");
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Seen\n",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .args(["test_cases/sweep/Errors.tla", "--sweep", "N=0;1;2;3;4"])
        .arg("--config")
        .arg(&cfg)
        .output()
        .expect("tla runs");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{stdout}");
    let errors: Vec<&str> = stdout
        .lines()
        .filter(|line| line.starts_with("  error: "))
        .collect();
    assert_eq!(
        errors,
        [
            "  error: the ASSUME at line 4, col 8 of module Errors evaluated to FALSE",
            "  error: Assertion failed: \"bad Init\"",
            "  error: Assertion failed: \"bad Next\"",
            "  error: Assertion failed: \"bad invariant\"",
        ]
    );
}
