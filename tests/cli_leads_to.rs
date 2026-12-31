//! The four configurations of #120, run through the `tla` binary: a `~>` property that fails
//! passed silently, and its expansion was evaluated as a state expression.

use std::path::PathBuf;
use std::process::Command;

const HOLDS: i32 = 0;
const PROPERTY_VIOLATED: i32 = 13;

const PROBE: &str = "---- MODULE Probe ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Step == x < 1 /\\ x' = x + 1
Next == Step \\/ UNCHANGED x
SpecNoFair == Init /\\ [][Next]_x
SpecFair == Init /\\ [][Next]_x /\\ WF_x(Step)
LeadsToNever == (x = 0) ~> (x = 2)
LeadsToOne == (x = 0) ~> (x = 1)
EventuallyOne == <>(x = 1)
Expanded == [](x = 0 => <>(x = 2))
====
";

fn check(specification: &str, property: &str) -> (i32, serde_json::Value) {
    let folder: PathBuf = std::env::temp_dir().join(format!(
        "tla-leads-to-{}-{specification}-{property}",
        std::process::id()
    ));
    std::fs::create_dir_all(&folder).expect("create the spec folder");
    std::fs::write(folder.join("Probe.tla"), PROBE).expect("write the spec");
    std::fs::write(
        folder.join("Probe.cfg"),
        format!("SPECIFICATION {specification}\nPROPERTY {property}\n"),
    )
    .expect("write the cfg");
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .current_dir(&folder)
        .args(["Probe.tla", "--check-liveness", "--json"])
        .output()
        .expect("run tla");
    std::fs::remove_dir_all(&folder).expect("remove the spec folder");
    let report = serde_json::from_slice(&output.stdout).expect("JSON on standard output");
    (output.status.code().expect("an exit status"), report)
}

fn assert_holds(specification: &str, property: &str) {
    let (status, report) = check(specification, property);
    assert_eq!(status, HOLDS, "{report}");
    assert_eq!(report["status"], "ok", "{report}");
    assert_eq!(
        report["properties_checked"],
        serde_json::json!([property]),
        "{report}"
    );
}

fn assert_violated(specification: &str, property: &str) {
    let (status, report) = check(specification, property);
    assert_eq!(status, PROPERTY_VIOLATED, "{report}");
    assert_eq!(report["status"], "liveness_violation", "{report}");
    assert_eq!(report["property"], property, "{report}");
}

#[test]
fn a_leads_to_property_that_fails_is_reported() {
    assert_violated("SpecFair", "LeadsToNever");
}

#[test]
fn the_expansion_of_leads_to_has_the_same_verdict() {
    assert_violated("SpecFair", "Expanded");
}

#[test]
fn a_property_that_needs_fairness_fails_without_it() {
    assert_violated("SpecNoFair", "EventuallyOne");
}

#[test]
fn a_property_that_holds_is_named_in_the_report() {
    assert_holds("SpecFair", "EventuallyOne");
    assert_holds("SpecFair", "LeadsToOne");
}
