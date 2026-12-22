use std::collections::BTreeSet;
use std::sync::Arc;

use tla_checker::ast::Env;
use tla_checker::checker::{CheckResult, CheckerConfig, check};
use tla_checker::parser::parse;

/// `\E p \in Procs : StepA(p) \/ StepB(p)` must attribute transitions to the
/// branch that fired, not to the enclosing `Next` definition.
const QUANTIFIED_DISJUNCTION: &str = r#"---- MODULE labels ----
VARIABLES pc
Procs == {1, 2}
Init == pc = [p \in Procs |-> "A"]
StepA(p) == pc[p] = "A" /\ pc' = [pc EXCEPT ![p] = "B"]
StepB(p) == pc[p] = "B" /\ pc' = [pc EXCEPT ![p] = "A"]
Next == \E p \in Procs : StepA(p) \/ StepB(p)
===="#;

fn labels(source: &str, use_inference_engine: bool) -> BTreeSet<String> {
    let spec = parse(source).expect("spec parses");
    let config = CheckerConfig {
        use_inference_engine,
        quiet: true,
        ..CheckerConfig::default()
    };
    let result = check(&spec, &Env::new(), &config);
    let CheckResult::Ok(stats) = result else {
        panic!("expected a clean check, got {result:?}");
    };
    stats
        .transitions_by_action
        .keys()
        .filter_map(|name| name.as_ref().map(Arc::to_string))
        .collect()
}

#[test]
fn quantified_disjunction_keeps_branch_labels_under_walker() {
    assert_eq!(
        labels(QUANTIFIED_DISJUNCTION, false),
        BTreeSet::from(["StepA".to_string(), "StepB".to_string()])
    );
}

#[test]
fn quantified_disjunction_keeps_branch_labels_under_inference() {
    assert_eq!(
        labels(QUANTIFIED_DISJUNCTION, true),
        BTreeSet::from(["StepA".to_string(), "StepB".to_string()])
    );
}

#[test]
fn top_level_disjunction_labels_are_unchanged() {
    let source = QUANTIFIED_DISJUNCTION.replace(
        "Next == \\E p \\in Procs : StepA(p) \\/ StepB(p)",
        "Next == (\\E p \\in Procs : StepA(p)) \\/ (\\E p \\in Procs : StepB(p))",
    );
    assert_eq!(
        labels(&source, false),
        BTreeSet::from(["StepA".to_string(), "StepB".to_string()])
    );
}

const LABELED_BRANCHES: &str = r#"---- MODULE labeled ----
VARIABLES pc
Procs == {1, 2}
Init == pc = [p \in Procs |-> "A"]
Next == \E p \in Procs : (forward(p) :: pc[p] = "A" /\ pc' = [pc EXCEPT ![p] = "B"])
                       \/ (back(p) :: pc[p] = "B" /\ pc' = [pc EXCEPT ![p] = "A"])
===="#;

#[test]
fn labels_with_parameters_name_the_branches_of_a_quantified_disjunction() {
    for use_inference_engine in [false, true] {
        assert_eq!(
            labels(LABELED_BRANCHES, use_inference_engine),
            BTreeSet::from(["back".to_string(), "forward".to_string()])
        );
    }
}

/// `<<A>>_v` as a disjunct of `Next` takes the name of `A`, as `[A]_v` does.
const ANGLE_ACTIONS: &str = r#"---- MODULE angle_labels ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Inc == x < 3 /\ x' = x + 1 /\ y' = y
Toggle == y' = 1 - y /\ x' = x
Next == <<Inc>>_x \/ <<Toggle>>_y
===="#;

#[test]
fn angle_action_disjuncts_take_the_name_of_their_action() {
    for use_inference_engine in [false, true] {
        assert_eq!(
            labels(ANGLE_ACTIONS, use_inference_engine),
            BTreeSet::from(["Inc".to_string(), "Toggle".to_string()])
        );
    }
}

#[test]
fn a_step_takes_the_innermost_label_of_its_disjunct() {
    for next in [
        r"\/ inc :: (x = 0 /\ x' = 1) \/ dbl :: (x = 1 /\ x' = 2) \/ top :: (x = 2 /\ x' = 0)",
        r"inc :: (x = 0 /\ x' = 1) \/ dbl :: (x = 1 /\ x' = 2) \/ top :: (x = 2 /\ x' = 0)",
        r"inc :: \E n \in {0} : (x = n /\ x' = 1) \/ dbl :: (x = 1 /\ x' = 2) \/ top :: (x = 2 /\ x' = n)",
        r"\E n \in {0} : inc :: (x = n /\ x' = 1) \/ dbl :: (x = 1 /\ x' = 2) \/ top :: (x = 2 /\ x' = n)",
        r"(FALSE /\ x' = x) \/ inc :: (x = 0 /\ x' = 1) \/ dbl :: (x = 1 /\ x' = 2) \/ top :: (x = 2 /\ x' = 0)",
    ] {
        let source =
            format!("---- MODULE nested ----\nVARIABLE x\nInit == x = 0\nNext == {next}\n====");
        for use_inference_engine in [false, true] {
            assert_eq!(
                labels(&source, use_inference_engine),
                BTreeSet::from(["inc".to_string(), "dbl".to_string(), "top".to_string()]),
                "{next}, inference engine: {use_inference_engine}"
            );
        }
    }
}
