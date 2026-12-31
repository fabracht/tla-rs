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

/// The value of the sweep takes the place of the definition that the cfg gives the
/// constant, which is not evaluated for a constraint that is FALSE either.
#[test]
fn a_swept_constant_is_not_what_the_cfg_replaces_it_by() {
    for (constant, unending, constraint, kind) in [
        (
            "Unending",
            "Endless",
            "ACTION_CONSTRAINT",
            "action constraint",
        ),
        ("Level", "EveryUp", "CONSTRAINT", "constraint"),
    ] {
        let cfg = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("sweep_replaced_{constant}.cfg"));
        let directives = format!(
            "CONSTANT N = 3\nCONSTANT Level <- Current\nCONSTANT Shown <- Announced\n\
                          CONSTANT Unending <- {unending}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n"
        );
        std::fs::write(&cfg, format!("{directives}{constraint} {constant}Large\n")).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .args(["test_cases/empty_init/Constrained.tla", "--sweep"])
            .arg(format!("{constant}=3;9"))
            .arg("--config")
            .arg(&cfg)
            .output()
            .expect("tla runs");
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(output.status.code(), Some(1), "{constant}: {stdout}");
        let error = format!("the {kind} {constant}Large is equal to FALSE");
        assert_eq!(stdout.matches(&error).count(), 1, "{constant}: {stdout}");
    }
}

/// With `--json` a sweep prints one object with what a run of each value prints.
#[test]
fn a_sweep_with_json_is_one_object() {
    let sweep = |values: &str, more: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .args(["test_cases/sweep/Errors.tla", "--allow-deadlock", "--json"])
            .args(["--count-satisfying", "Low", "--sweep", values])
            .args(more)
            .output()
            .expect("tla runs");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let report: serde_json::Value =
            serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("{e}: {stdout}"));
        (output.status.code(), report)
    };
    let (code, report) = sweep("N=1;4", &[]);
    assert_eq!(code, Some(1), "{report}");
    assert_eq!(report["constant"], "N");
    let runs = report["runs"].as_array().expect("a list of runs");
    assert_eq!(runs.len(), 2, "{report}");
    assert_eq!(runs[0]["value"], 1);
    assert_eq!(runs[0]["result"]["status"], "init_error");
    assert_eq!(runs[1]["value"], 4);
    assert_eq!(runs[1]["result"]["status"], "ok");
    assert_eq!(runs[1]["result"]["stats"]["states_explored"], 2);
    assert_eq!(runs[1]["result"]["properties"][0]["name"], "Low");
    assert_eq!(runs[1]["result"]["properties"][0]["satisfied"], 1);
    let (code, report) = sweep("N=4;5", &[]);
    assert_eq!(code, Some(0), "{report}");
}
