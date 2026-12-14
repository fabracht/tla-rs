use std::process::Command;

const FIXTURES: &str = "test_cases/tlc_statistics";

fn run(args: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .args(args)
        .current_dir(FIXTURES)
        .output()
        .unwrap_or_else(|e| panic!("failed to run tla {args:?}: {e}"));
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn statistics_lines(stdout: &str) -> Vec<&str> {
    stdout
        .lines()
        .filter(|line| line.contains("states left on queue"))
        .collect()
}

fn assert_tlc_statistics(spec: &str, generated: usize, distinct: usize, left: usize) {
    let stdout = run(&[spec]);
    let expected = format!(
        "{generated} states generated, {distinct} distinct states found, {left} states left on queue."
    );
    assert_eq!(
        statistics_lines(&stdout),
        vec![expected.as_str()],
        "stdout of {spec}:\n{stdout}"
    );
}

#[test]
fn generated_counts_successors_that_reach_an_already_found_state() {
    assert_tlc_statistics("Dup.tla", 11, 4, 0);
}

#[test]
fn generated_counts_every_witness_of_an_action_that_yields_the_same_successor() {
    assert_tlc_statistics("SameDup.tla", 7, 2, 0);
}

#[test]
fn generated_counts_duplicate_initial_states() {
    assert_tlc_statistics("InitDup.tla", 5, 2, 0);
}

#[test]
fn successors_outside_the_constraint_are_generated_but_not_distinct() {
    assert_tlc_statistics("Con.tla", 11, 5, 0);
}

#[test]
fn initial_states_outside_the_constraint_are_generated_but_not_distinct() {
    assert_tlc_statistics("InitCon.tla", 9, 3, 0);
}

#[test]
fn distinct_states_are_counted_after_symmetry_reduction() {
    assert_tlc_statistics("Sym.tla", 7, 4, 0);
}

#[test]
fn distinct_states_are_counted_after_view_deduplication() {
    assert_tlc_statistics("View.tla", 10, 5, 0);
}

#[test]
fn a_deadlock_leaves_the_unexplored_states_on_the_queue() {
    assert_tlc_statistics("Dead.tla", 8, 5, 1);
}

#[test]
fn an_invariant_violation_counts_the_violating_state_as_distinct_but_not_queued() {
    assert_tlc_statistics("Inv.tla", 22, 16, 4);
}

#[test]
fn duplicates_generated_before_the_violating_successor_are_counted() {
    assert_tlc_statistics("EarlyDup.tla", 4, 3, 1);
}

#[test]
fn witnesses_of_an_existential_before_the_violating_successor_are_counted() {
    assert_tlc_statistics("EarlyDup2.tla", 6, 4, 1);
}

#[test]
fn tlcget_generated_counts_each_successor_as_it_is_checked() {
    let stdout = run(&["GenDup.tla"]);
    assert!(
        stdout.contains("Counterexample trace (2 states)"),
        "stdout:\n{stdout}"
    );
    assert_eq!(
        statistics_lines(&stdout),
        vec!["5 states generated, 3 distinct states found, 1 states left on queue."],
        "stdout:\n{stdout}"
    );
}

#[test]
fn a_violating_successor_outside_the_constraint_is_not_distinct() {
    assert_tlc_statistics("ConViol.tla", 3, 2, 1);
}

#[test]
fn an_action_property_violation_reports_the_search_so_far() {
    assert_tlc_statistics("ActProp.tla", 7, 4, 1);
}

#[test]
fn a_liveness_check_reports_the_whole_state_search() {
    assert_tlc_statistics("Live.tla", 7, 3, 0);
}

#[test]
fn a_liveness_violation_reports_the_whole_state_search() {
    assert_tlc_statistics("LiveFail.tla", 7, 3, 0);
}

#[test]
fn a_violation_by_an_initial_state_prints_no_statistics_line() {
    for spec in ["InitInv.tla", "InitProp.tla"] {
        let stdout = run(&[spec]);
        assert!(
            statistics_lines(&stdout).is_empty(),
            "stdout of {spec}:\n{stdout}"
        );
        assert!(stdout.contains("violated"), "stdout of {spec}:\n{stdout}");
    }
}

#[test]
fn the_state_limit_leaves_the_unexplored_states_on_the_queue() {
    let stdout = run(&["Inv.tla", "--max-states", "5"]);
    assert_eq!(
        statistics_lines(&stdout),
        vec!["11 states generated, 9 distinct states found, 4 states left on queue."],
        "stdout:\n{stdout}"
    );
}

#[test]
fn json_stats_carry_the_tlc_statistics() {
    let stdout = run(&["Inv.tla", "--json"]);
    let report: serde_json::Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("stdout is not JSON ({e}):\n{stdout}"));
    let stats = &report["stats"];
    assert_eq!(stats["states_generated"], 22, "{report}");
    assert_eq!(stats["distinct_states"], 16, "{report}");
    assert_eq!(stats["states_left_on_queue"], 4, "{report}");
}
