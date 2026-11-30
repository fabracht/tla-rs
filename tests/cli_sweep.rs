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
