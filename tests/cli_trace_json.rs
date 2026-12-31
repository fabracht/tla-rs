use std::process::Command;

fn trace_json(spec: &str, extra: &[&str]) -> String {
    let name = std::path::Path::new(spec)
        .file_stem()
        .and_then(|stem| stem.to_str())
        .expect("spec file name");
    let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}.json"));
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(spec)
        .args(extra)
        .arg("--trace-json")
        .arg(&path)
        .output()
        .expect("tla runs");
    assert!(!output.status.success(), "{spec} fails");
    std::fs::read_to_string(&path).expect("trace written")
}

#[test]
fn trace_json_of_an_evaluation_error_names_the_steps_before_it() {
    let text = trace_json(
        "test_cases/should_error/next_error_actions.tla",
        &["--allow-deadlock"],
    );
    let trace: serde_json::Value = serde_json::from_str(&text).expect("trace is JSON");
    let actions: Vec<Option<&str>> = trace
        .as_array()
        .expect("a list of steps")
        .iter()
        .map(|step| step["action"].as_str())
        .collect();
    assert_eq!(actions, [None, Some("Inc"), Some("Inc")], "got: {text}");
}

#[test]
fn trace_json_names_the_action_of_every_step() {
    let text = trace_json("test_cases/should_violate/trace_json_actions.tla", &[]);
    let trace: serde_json::Value = serde_json::from_str(&text).expect("trace is JSON");
    let steps = trace.as_array().expect("a list of steps");
    assert!(steps.len() >= 3, "got: {text}");
    assert!(
        steps[0]["action"].is_null(),
        "the initial state has no action: {text}"
    );
    for step in &steps[1..] {
        let action = step["action"].as_str();
        assert!(
            matches!(action, Some("Inc") | Some("Double")),
            "every step names its action: {text}"
        );
    }
}

const COUNTER: &str = "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nInc == x < 2 /\\ x' = x + 1\n\
                       Reset == x = 2 /\\ x' = 0\nNext == Inc \\/ Reset\n\
                       Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nDone == <>(x = 3)\n\
                       Two == x # 2\nSmall == [][x' < 2]_x\nTrue == x < 3\nFails == x = 0 \\/ (<<7>>)[x + 1] = 7";

const FAILS_AT_TWO: [(Option<&str>, i64); 3] = [(None, 0), (Some("Inc"), 1), (Some("Inc"), 2)];

/// What a run of the counter with `cfg` and `args` prints, and the files `--trace-json` and
/// `--save-counterexample` name after it, `null` for one that is not written.
fn exported(
    name: &str,
    cfg: &str,
    args: &[&str],
) -> (std::process::Output, [serde_json::Value; 2]) {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("export_{name}"));
    std::fs::create_dir_all(&dir).expect("folder");
    let spec = format!("---- MODULE Counter ----\n{COUNTER}\n====\n");
    std::fs::write(dir.join("Counter.tla"), spec).expect("spec");
    std::fs::write(dir.join("Counter.cfg"), cfg).expect("cfg");
    let files = ["trace.json", "saved.json"].map(|file| dir.join(file));
    for file in files.iter().filter(|file| file.exists()) {
        std::fs::remove_file(file).expect("old file");
    }
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(dir.join("Counter.tla"))
        .args(args)
        .arg("--trace-json")
        .arg(&files[0])
        .arg("--save-counterexample")
        .arg(&files[1])
        .output()
        .expect("tla runs");
    let written = files.map(|file| match std::fs::read_to_string(file) {
        Ok(text) => serde_json::from_str(&text).expect("JSON"),
        Err(_) => serde_json::Value::Null,
    });
    (output, written)
}

fn steps(trace: &serde_json::Value) -> Vec<(Option<&str>, i64)> {
    let steps = trace.as_array().expect("a list of steps").iter();
    steps
        .map(|step| {
            let x = step["state"]["x"].as_i64().expect("a number");
            (step["action"].as_str(), x)
        })
        .collect()
}

/// #304
#[test]
fn json_output_does_not_keep_a_trace_from_its_files() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Two\n";
    let (output, [trace, saved]) = exported("json", cfg, &["--json"]);
    assert_eq!(steps(&trace), FAILS_AT_TWO);
    assert_eq!(steps(&saved["trace"]), FAILS_AT_TWO);
    assert_eq!(saved["invariant"], "Two");
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("standard output is the report alone");
    assert_eq!(report["status"], "invariant_violation");
}

/// #304
#[test]
fn a_run_that_continues_exports_the_first_trace_it_recorded() {
    let invariants = "INIT Init\nNEXT Next\nINVARIANTS True Two\n";
    let property = "INIT Init\nNEXT Next\nPROPERTY Small\n";
    for (name, cfg, invariant, index) in [
        ("continue_invariant", invariants, Some("Two"), Some(1)),
        ("continue_property", property, None, None),
    ] {
        let (_, [trace, saved]) = exported(name, cfg, &["--continue"]);
        assert_eq!(steps(&trace), FAILS_AT_TWO, "{name}");
        assert_eq!(steps(&saved["trace"]), FAILS_AT_TWO, "{name}");
        assert_eq!(saved["invariant"].as_str(), invariant, "{name}");
        assert_eq!(saved["violated_invariant_index"].as_i64(), index, "{name}");
        assert_eq!(saved["property"].is_null(), invariant.is_some(), "{name}");
    }
}

/// #304
#[test]
fn a_liveness_violation_exports_its_prefix_and_cycle() {
    for engine in ["tableau", "legacy"] {
        let cfg = "SPECIFICATION Spec\nPROPERTY Done\n";
        let args = ["--liveness-engine", engine];
        let (_, [trace, saved]) = exported(&format!("live_{engine}"), cfg, &args);
        assert_eq!(trace["property"], "Done", "{engine}");
        let of = |part: &str| {
            steps(&trace[part])
                .into_iter()
                .map(|(_, x)| x)
                .collect::<Vec<_>>()
        };
        let (prefix, cycle) = (of("prefix"), of("cycle"));
        assert_eq!(prefix.last(), cycle.first(), "{engine}");
        assert_eq!(cycle.len(), 3, "{engine}");
        let around: Vec<i64> = steps(&saved["trace"]).into_iter().map(|(_, x)| x).collect();
        assert_eq!(around.len(), prefix.len() + cycle.len(), "{engine}");
        assert_eq!(saved["property"], "Done", "{engine}");
        assert_eq!(around[0], 0, "{engine}");
        for step in around.windows(2) {
            assert_eq!(step[1], (step[0] + 1) % 3, "{engine}: {around:?}");
        }
    }
}

/// #304
#[test]
fn a_run_without_a_trace_says_that_it_writes_none() {
    let (output, written) = exported("none", "INIT Init\nNEXT Next\nINVARIANT True\n", &[]);
    assert!(output.status.success());
    assert!(written.iter().all(serde_json::Value::is_null));
    let said = String::from_utf8_lossy(&output.stderr);
    assert_eq!(said.matches("the run has no trace").count(), 2, "{said}");
}

/// #304
#[test]
fn every_trace_can_be_saved() {
    let spec = |rest: &str| format!("INIT Init\nNEXT Next\n{rest}\n");
    let to_two = [(None, 0), (Some("Inc"), 1), (Some("Inc"), 2)];
    for (name, cfg, length, property) in [
        ("saved_property", spec("PROPERTY Small"), 3, Some("Small")),
        (
            "saved_deadlock",
            "INIT Init\nNEXT Inc\nINVARIANT True\n".into(),
            3,
            None,
        ),
        ("saved_error", spec("INVARIANT Fails"), 2, None),
    ] {
        let (_, [trace, saved]) = exported(name, &cfg, &[]);
        assert_eq!(steps(&trace), to_two[..length], "{name}");
        assert_eq!(steps(&saved["trace"]), to_two[..length], "{name}");
        assert_eq!(saved["property"].as_str(), property, "{name}");
        assert!(saved["invariant"].is_null(), "{name}");
    }
}

/// #304
#[test]
fn a_mode_that_exports_no_trace_says_so() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Two\n";
    for (name, args) in [
        ("validate", ["--validate"].as_slice()),
        ("scenario", &["--scenario", "step: x' = 1"]),
    ] {
        let (output, written) = exported(name, cfg, args);
        assert!(written.iter().all(serde_json::Value::is_null), "{name}");
        let said = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            said.matches("exports no trace").count(),
            2,
            "{name}: {said}"
        );
    }
}
