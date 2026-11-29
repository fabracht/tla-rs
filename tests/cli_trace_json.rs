use std::process::Command;

#[test]
fn trace_json_names_the_action_of_every_step() {
    let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("trace_json_actions.json");
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("test_cases/should_violate/trace_json_actions.tla")
        .arg("--trace-json")
        .arg(&path)
        .output()
        .expect("tla runs");
    assert!(!output.status.success(), "Inv is violated");
    let text = std::fs::read_to_string(&path).expect("trace written");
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
