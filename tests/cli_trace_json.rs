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
