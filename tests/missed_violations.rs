use std::process::Command;

fn check(spec: &str, engine: &str) -> (Option<i32>, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .env("TLA_ENGINE", engine)
        .arg(format!("test_cases/{spec}.tla"))
        .output()
        .expect("tla runs");
    let printed = [output.stdout, output.stderr].concat();
    (
        output.status.code(),
        String::from_utf8_lossy(&printed).into_owned(),
    )
}

/// `TLCGet("level")` in a fairness action is the level of the state the step leaves
/// (#753), as in TLC: `A` is never enabled in the initial state of the first
/// specification, so its behaviors may stay there.
#[test]
fn a_fairness_action_reads_the_level_of_its_state() {
    for engine in ["walker", "inference"] {
        let (status, printed) = check("should_violate/fairness_level_after", engine);
        assert_eq!(status, Some(13), "{engine}: {printed}");
        let (status, printed) = check("should_pass/fairness_level_before", engine);
        assert_eq!(status, Some(0), "{engine}: {printed}");
    }
}

/// `SelectSeq(s, Op)'` and `SortSeq(s, Op)'` read the next state in the operator that `Op`
/// names (#752), as with a `LAMBDA`.
#[test]
fn a_primed_sequence_operator_applies_a_named_operator_in_the_next_state() {
    for engine in ["walker", "inference"] {
        let (status, printed) = check("should_pass/sequence_operator_primed", engine);
        assert_eq!(status, Some(0), "{engine}: {printed}");
        assert!(printed.contains("3 distinct"), "{engine}: {printed}");
    }
}

/// Both engines explore every combination of the values a step allows, however many there
/// are (#614).
#[test]
fn a_step_with_many_combinations_of_values_is_explored_in_full() {
    for engine in ["walker", "inference"] {
        let (status, printed) = check("should_violate/many_combinations", engine);
        assert_eq!(status, Some(12), "{engine}: {printed}");
        assert!(printed.contains("Inv"), "{engine}: {printed}");
    }
}
