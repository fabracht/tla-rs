//! What a set built from `Nat` or `Int` answers, however it is written, bound or
//! held: `tests/infinite_sets/expressions.txt` lists definitions with an invariant
//! `Inv` over `x`, which is 1000 in the initial state and 1 in the next, and
//! `tests/infinite_sets/specs` holds whole specs. Each verdict is the one TLA+
//! gives the invariant, or an error where only the elements of an infinite set
//! could tell; TLC's outcome is recorded beside it, an error whenever it differs.

use std::fmt::Write;
use std::path::Path;

use tla_checker::ast::Env;
use tla_checker::checker::{CheckResult, CheckerConfig, check};
use tla_checker::config::{apply_config, override_operators, parse_cfg};
use tla_checker::parser::parse;

const FOLDER: &str = "tests/infinite_sets";

fn check_source(
    source: &str,
    cfg: &str,
    path: &Path,
    use_inference_engine: bool,
    symbolic_integers: bool,
) -> CheckResult {
    let mut spec = parse(source).unwrap_or_else(|error| panic!("{source}\n{}", error.message));
    tla_checker::modules::merge_extended_declarations(&mut spec, path).expect("modules load");
    let cfg = parse_cfg(cfg).expect("the cfg parses");
    let mut spec =
        override_operators(&cfg, spec, source, Some(path), &[]).expect("the overrides apply");
    let mut domains = Env::new();
    let mut config = CheckerConfig {
        spec_path: Some(path.to_path_buf()),
        use_inference_engine,
        ..Default::default()
    };
    apply_config(&cfg, &mut spec, &mut domains, &mut config, &[], &[], false)
        .expect("the cfg applies");
    config.symbolic_integers |= symbolic_integers;
    config.quiet = true;
    check(&spec, &domains, &config)
}

fn verdict(result: &CheckResult) -> &'static str {
    match result {
        CheckResult::Ok(_) => "holds",
        CheckResult::InvariantViolation(..) | CheckResult::PropertyViolation { .. } => "violated",
        CheckResult::Deadlock(..) => "deadlock",
        _ => "error",
    }
}

struct Case {
    expected: String,
    source: String,
}

fn cases() -> Vec<Case> {
    let text = std::fs::read_to_string(format!("{FOLDER}/expressions.txt")).expect("the cases");
    text.split("---- ")
        .filter(|case| !case.is_empty())
        .map(|case| {
            let (header, body) = case.split_once('\n').expect("a header line");
            let (outcomes, modules) = header.split_once(')').expect("the outcome of TLC");
            let expected = outcomes.split(' ').next().expect("a verdict");
            Case {
                expected: expected.to_string(),
                source: format!(
                    "---- MODULE Case ----\n\
                     EXTENDS Integers, Sequences, FiniteSets, TLC{modules}\n\
                     VARIABLE x\n{body}\
                     Init == x = 1000\nNext == x' = 1001 - x\n====\n"
                ),
            }
        })
        .collect()
}

fn wrong_verdicts(use_inference_engine: bool, symbolic_integers: bool) -> String {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let mut wrong = String::new();
    for Case { expected, source } in cases() {
        let result = check_source(
            &source,
            cfg,
            Path::new("Case.tla"),
            use_inference_engine,
            symbolic_integers,
        );
        let found = verdict(&result);
        if found != expected && !(symbolic_integers && found == "error") {
            writeln!(wrong, "expected {expected}, found {found}:\n{source}").expect("a string");
        }
    }
    wrong
}

#[test]
fn expressions_over_infinite_sets_have_their_verdict() {
    assert!(cases().len() > 300);
    for use_inference_engine in [false, true] {
        let wrong = wrong_verdicts(use_inference_engine, false);
        assert!(
            wrong.is_empty(),
            "inference={use_inference_engine}\n{wrong}"
        );
    }
}

/// With `--symbolic-integers` a construct that enumerates within the bound is an
/// error, so a verdict that changes otherwise would come from an enumeration that
/// nothing reports.
#[test]
fn no_verdict_changes_when_nothing_is_enumerated_within_the_bound() {
    let wrong = wrong_verdicts(false, true);
    assert!(wrong.is_empty(), "{wrong}");
}

fn check_spec(name: &str, cfg: &str, use_inference_engine: bool) -> CheckResult {
    let path = format!("{FOLDER}/specs/{name}.tla");
    let source = std::fs::read_to_string(&path).expect("the spec");
    check_source(&source, cfg, Path::new(&path), use_inference_engine, false)
}

#[test]
fn specs_with_infinite_sets_have_their_verdict() {
    for (name, expected, states) in [
        ("Assumptions", "holds", Some(2)),
        ("ConstantDifference", "holds", Some(2)),
        ("ConstantEquality", "error", None),
        ("ConstantFilter", "holds", Some(2)),
        ("ConstantFunctions", "holds", Some(1)),
        ("ConstantIntersection", "holds", Some(1)),
        ("ConstantProduct", "holds", Some(1)),
        ("ConstantRecords", "holds", Some(1)),
        ("ConstantSequences", "holds", Some(2)),
        ("EveryPlace", "violated", None),
        ("FilterInInit", "holds", Some(5)),
        ("FilterOverOperatorInInit", "holds", Some(4)),
        ("FilterOverOperatorInNext", "violated", None),
        ("FiniteIntersectionInVariable", "holds", Some(4)),
        ("FunctionInVariable", "error", None),
        ("FunctionInVariableDomain", "error", None),
        ("FunctionInVariableUpdated", "error", None),
        ("FunctionSetInInit", "error", None),
        ("GuardOverStrings", "holds", Some(2)),
        ("InitGuards", "holds", Some(4)),
        ("Messages", "holds", Some(4)),
        ("NextGuards", "holds", Some(3)),
        ("OverriddenInt", "holds", Some(5)),
        ("OverriddenNat", "holds", Some(4)),
        ("PrimedMembership", "holds", Some(6)),
        ("Properties", "holds", Some(1)),
        ("RecursiveOverSubsets", "holds", Some(2)),
        ("Registers", "holds", Some(1)),
        ("Symmetry", "holds", Some(4)),
        ("SymmetryOverNat", "error", None),
        ("TypeInvariant", "holds", Some(14)),
        ("View", "error", None),
    ] {
        let cfg = std::fs::read_to_string(format!("{FOLDER}/specs/{name}.cfg")).expect("the cfg");
        for use_inference_engine in [false, true] {
            let result = check_spec(name, &cfg, use_inference_engine);
            let context = format!("{name} inference={use_inference_engine}: {result:?}");
            assert_eq!(verdict(&result), expected, "{context}");
            if let (Some(states), CheckResult::Ok(stats)) = (states, &result) {
                assert_eq!(stats.states_explored, states, "{context}");
            }
        }
    }
}

/// `S` is enumerated within the bound in the first states and asked about in the
/// last ones: what the first left behind must not answer.
#[test]
fn a_set_enumerated_within_the_bound_still_answers_as_the_infinite_set() {
    for (invariant, expected) in [
        ("InvCard1", "error"),
        ("InvCard2", "error"),
        ("InvCard3", "error"),
        ("InvCard4", "error"),
        ("InvEq", "error"),
        ("InvEqNot", "error"),
        ("InvSub", "error"),
        ("InvIn", "holds"),
        ("InvNotIn", "violated"),
        ("InvTuple", "holds"),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT {invariant}\n");
        for use_inference_engine in [false, true] {
            let result = check_spec("EnumeratedThenAsked", &cfg, use_inference_engine);
            assert_eq!(
                verdict(&result),
                expected,
                "{invariant} inference={use_inference_engine}: {result:?}"
            );
        }
    }
}
