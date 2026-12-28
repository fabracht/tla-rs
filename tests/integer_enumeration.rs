//! `Nat` and `Int` are infinite: an expression that needs all their elements is an error
//! that names the set, as in TLC, and one that only asks what is in them has its value
//! (#430). The expected outcomes are TLC's (v1.8.0), where a test does not say otherwise, on
//! both engines.

use std::path::Path;
use std::process::Command;

use tla_checker::ast::Env;
use tla_checker::checker::{CheckResult, CheckerConfig, check};
use tla_checker::config::{apply_config, override_operators, parse_cfg};
use tla_checker::parser::parse;

/// What a run ends with: the number of distinct states, or an error for a set that
/// cannot be enumerated.
#[derive(Debug, PartialEq, Clone, Copy)]
enum Outcome {
    States(usize),
    NotEnumerable,
}
use Outcome::{NotEnumerable, States};

const BEHAVIOR: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

fn result(body: &str, cfg: &str, use_inference_engine: bool) -> CheckResult {
    let source =
        format!("---- MODULE Case ----\nEXTENDS Integers, Sequences, FiniteSets\n{body}\n====\n");
    let path = Path::new("Case.tla");
    let mut spec = parse(&source).unwrap_or_else(|error| panic!("{source}\n{}", error.message));
    tla_checker::modules::merge_extended_declarations(&mut spec, path).expect("modules load");
    let cfg = parse_cfg(cfg).expect("the cfg parses");
    let mut spec =
        override_operators(&cfg, spec, &source, Some(path), &[]).expect("the overrides apply");
    let mut domains = Env::new();
    let mut config = CheckerConfig {
        spec_path: Some(path.to_path_buf()),
        use_inference_engine,
        quiet: true,
        ..Default::default()
    };
    apply_config(&cfg, &mut spec, &mut domains, &mut config, &[], &[], false)
        .expect("the cfg applies");
    check(&spec, &domains, &config)
}

fn assert_outcome(body: &str, cfg: &str, expected: Outcome) {
    for use_inference_engine in [false, true] {
        let result = result(body, cfg, use_inference_engine);
        let agrees = match (&result, expected) {
            (CheckResult::Ok(stats), States(states)) => stats.distinct_states == states,
            (
                CheckResult::InitError(error, _)
                | CheckResult::NextError(error, ..)
                | CheckResult::InvariantError(error, ..),
                NotEnumerable,
            ) => error.to_string().contains("enumerate"),
            _ => false,
        };
        assert!(
            agrees,
            "inference={use_inference_engine}: expected {expected:?}, got {result:?}\n{body}"
        );
    }
}

#[test]
fn an_initial_predicate_that_lists_the_integers_is_an_error() {
    for (init, expected) in [
        (r"x \in Int", NotEnumerable),
        (r"x \in Nat /\ x < 3", NotEnumerable),
        (r"x \in Nat /\ x = 3", NotEnumerable),
        (r"x = 3 /\ x \in Nat", States(1)),
        (r"x \in 0..5 /\ x \in Nat \ {0}", States(5)),
        (r"x \in Nat \ {0}", NotEnumerable),
        (r"x \in {n \in Nat : n < 3}", NotEnumerable),
        (r"x \in {n + 1 : n \in Nat}", NotEnumerable),
        (r"x \in [{1} -> Nat]", NotEnumerable),
        (r"x \in [a : Nat]", NotEnumerable),
        (r"x \in Nat \cap 0..3", States(4)),
        (r"x = 1 \/ x \in Nat", NotEnumerable),
        (r"x = 1 \/ \E n \in Nat : x = n", NotEnumerable),
        (r"x = CHOOSE n \in Nat : n > 3", NotEnumerable),
        (r"x = CHOOSE n \in 0..9 : n \in Nat /\ n > 3", States(1)),
        (r"x = 0 /\ (TRUE \/ x \in Nat)", States(1)),
    ] {
        let body = format!("VARIABLE x\nInit == {init}\nNext == UNCHANGED x");
        assert_outcome(&body, BEHAVIOR, expected);
    }
}

/// Only an infinite set before a FALSE conjunct matters: a finite one that depends on a value
/// assigned before it is not an error.
#[test]
fn a_finite_set_before_a_false_conjunct_is_no_error() {
    for (next, expected) in [
        (r"y' = 2 /\ x' \in 0..y' /\ x' = x + 1 /\ x < 2", States(3)),
        (
            r"y' = (y + 1) % 3 /\ x' \in {y', y' + 1} /\ x' \in 0..2 /\ y < 2",
            States(4),
        ),
        (r"x' = x + 1 /\ y' = 0 /\ y' \in 0..x' /\ x < 2", States(3)),
        (r"y' = 2 /\ x' \in Nat /\ x = 5", NotEnumerable),
        (r"y' = 2 /\ y' \in Nat /\ x' = x + 1 /\ x < 2", States(3)),
        (r"y' = 2 /\ x' \in Seq({y'}) /\ x = 5", NotEnumerable),
        (r"y' = 2 /\ x' \in Naturals /\ x = 5", NotEnumerable),
    ] {
        let body = format!(
            "VARIABLES x, y\nNaturals == {{n \\in Nat : n > 0}}\n\
             Init == x = 0 /\\ y = 0\nNext == {next}"
        );
        assert_outcome(&body, BEHAVIOR, expected);
    }
}

/// The infinite set before a FALSE conjunct can be a part of a constant, of a bound value or of
/// the state. TLC refuses a state that holds `Nat`, so its outcomes are these only where the
/// step does not read `s` and `s` is left out.
#[test]
fn an_infinite_set_reached_through_a_value_before_a_false_conjunct_is_an_error() {
    for (next, expected) in [
        (r"x' \in C.n /\ x = 5 /\ s' = s", NotEnumerable),
        (r"x' \in C.n /\ x = 0 /\ s' = s", NotEnumerable),
        (r"x' \in UNION {C.n} /\ x = 5 /\ s' = s", NotEnumerable),
        (
            r"\E r \in {[n |-> Nat]} : x' \in r.n /\ x = 5 /\ s' = s",
            NotEnumerable,
        ),
        (r"x' \in s.n /\ x = 5 /\ s' = s", NotEnumerable),
        (r"x' \in s.m /\ x = 5 /\ s' = s", States(1)),
        (r"x = 5 /\ x' \in s.n /\ s' = s", States(1)),
    ] {
        let body = format!(
            "CONSTANT C\nVARIABLES x, s\nRecord == [n |-> Nat]\n\
             Init == x = 0 /\\ s = [n |-> Nat, m |-> {{1}}]\nNext == {next}"
        );
        assert_outcome(
            &body,
            &format!("{BEHAVIOR}CONSTANT C <- Record\n"),
            expected,
        );
    }
}

/// The question for infinite sets is not answered by an earlier one for other parts of the
/// instances, which a call with a parameter used often asks.
#[test]
fn an_infinite_set_in_an_instance_is_found_after_a_call_that_looked_through_the_instances() {
    let path = Path::new("test_cases/walker/integers_in_instance_after_call.tla");
    let source = std::fs::read_to_string(path).expect("the spec is there");
    let spec = parse(&source).expect("the spec parses");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            spec_path: Some(path.to_path_buf()),
            use_inference_engine,
            quiet: true,
            ..Default::default()
        };
        let result = check(&spec, &Env::new(), &config);
        assert!(
            matches!(&result, CheckResult::NextError(error, ..) if error.to_string().contains("enumerate")),
            "inference={use_inference_engine}: {result:?}"
        );
    }
}

/// The infinite set before a FALSE conjunct can be an argument of the instance the action is
/// taken from, or the value of a register.
#[test]
fn an_infinite_set_given_to_an_instance_or_a_register_is_found_before_a_false_conjunct() {
    let path = Path::new("test_cases/walker/integers_as_instance_argument.tla");
    let source = std::fs::read_to_string(path).expect("the spec is there");
    for use_inference_engine in [false, true] {
        for next in ["OfArgument", "OfRegister"] {
            let mut spec = parse(&source).expect("the spec parses");
            let mut config = CheckerConfig {
                spec_path: Some(path.to_path_buf()),
                use_inference_engine,
                quiet: true,
                ..Default::default()
            };
            let cfg = parse_cfg(&format!("INIT Init\nNEXT {next}\n")).expect("the cfg parses");
            apply_config(
                &cfg,
                &mut spec,
                &mut Env::new(),
                &mut config,
                &[],
                &[],
                false,
            )
            .expect("the cfg applies");
            let result = check(&spec, &Env::new(), &config);
            assert!(
                matches!(&result, CheckResult::NextError(error, ..) if error.to_string().contains("enumerate")),
                "{next}, inference={use_inference_engine}: {result:?}"
            );
        }
    }
}

/// A counted definition that fails has no value: the output says so instead of only counting
/// the state as not satisfying it.
#[test]
fn a_counted_definition_that_lists_the_integers_is_reported() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("integer_enumeration_counted");
    std::fs::create_dir_all(&dir).expect("the folder is made");
    let spec = "---- MODULE Counted ----\nEXTENDS Integers\nCONSTANT N\nVARIABLE x\n\
                Init == x = 0\nNext == x < N /\\ x' = x + 1\n\
                Found == \\E n \\in Nat : n = x\nSmall == x < 2\n====\n";
    std::fs::write(dir.join("Counted.tla"), spec).expect("the spec is written");
    std::fs::write(
        dir.join("Counted.cfg"),
        format!("{BEHAVIOR}CONSTANT N = 3\n"),
    )
    .expect("the cfg is written");
    let output = |options: &[&str]| {
        let run = Command::new(env!("CARGO_BIN_EXE_tla"))
            .args(["Counted.tla", "--count-satisfying", "Found"])
            .args(["--count-satisfying", "Small"])
            .args(options)
            .current_dir(&dir)
            .output()
            .expect("tla runs");
        String::from_utf8_lossy(&run.stdout).into_owned()
    };
    let reason = "cannot enumerate the infinite set Nat";
    let counted = output(&[]);
    assert!(
        counted.contains(&format!("Found: no value in 4 states: {reason}")),
        "{counted}"
    );
    assert!(!counted.contains("Small: no value"), "{counted}");
    let swept = output(&["--sweep", "N=0;2"]);
    for states in ["1 state", "3 states"] {
        assert!(
            swept.contains(&format!("Found: no value in {states}: {reason}")),
            "{swept}"
        );
    }
}

#[test]
fn a_next_state_action_that_lists_the_integers_is_an_error() {
    for (next, expected) in [
        (r"x' = IF \A q \in Int : FALSE THEN 1 ELSE 0", NotEnumerable),
        (r"x' \in Nat /\ UNCHANGED x", NotEnumerable),
        (r"UNCHANGED x /\ x' \in Nat", States(1)),
        (r"x' \in Nat /\ x' = x", NotEnumerable),
        (r"x' = x /\ x' \in Nat", States(1)),
        (r"x' = 1000 /\ x' \in Nat", States(2)),
        (r"x' \in 0..3 /\ x' \in Nat", States(4)),
        (r"(x' = 1 \/ x' \in Nat) /\ UNCHANGED x", NotEnumerable),
        (r"x' = 1 /\ (x' \in Nat \/ x' = 2)", States(2)),
        (r"x' = 1 \/ \E n \in Nat : x' = n", NotEnumerable),
        (r"x = 1 /\ x' \in Nat", States(1)),
        (r"x' \in Nat /\ x = 5", NotEnumerable),
        (r"x' = x /\ x' \in Nat /\ x = 5", States(1)),
        (r"x' = 1 /\ x' = 2 /\ x' \in Nat /\ x = 5", States(1)),
        (r"x' = 1 /\ (\A n \in Nat : n = n) /\ x = 5", NotEnumerable),
        (r"\A i \in {1} : x' \in Nat /\ UNCHANGED x", NotEnumerable),
        (r"LET S == Nat IN x' \in S /\ UNCHANGED x", NotEnumerable),
        (r"x' \in {n \in Nat : n < 3} /\ UNCHANGED x", NotEnumerable),
        (r"x' \in Seq(Nat) /\ x' = <<1>>", NotEnumerable),
        (r"x' = <<1>> /\ x' \in Seq(Nat)", States(2)),
        (r"x' \in Nat \cap 0..3", States(4)),
        (r"x' = CHOOSE n \in Nat : n = 1", NotEnumerable),
    ] {
        let body = format!("VARIABLE x\nInit == x = 0\nNext == {next}");
        assert_outcome(&body, BEHAVIOR, expected);
    }
}

/// `f'[1] \in Nat` tests a function that has its value, also one above any range that
/// was once listed for `Nat`.
#[test]
fn a_part_of_an_assigned_variable_is_tested() {
    for (next, expected) in [
        (r"f' = [f EXCEPT ![1] = 500] /\ f'[1] \in Nat", States(2)),
        (r"f' = f /\ \A i \in 1..2 : f'[i] \in Nat", States(1)),
        (r"f' = f /\ f'[1] \in 1..2", States(1)),
        (r"f'[1] \in Nat /\ f' = f", NotEnumerable),
        (r"f' \in [1..2 -> Nat] /\ f' = f", NotEnumerable),
        (r"f' = f /\ f' \in [1..2 -> Nat]", States(1)),
    ] {
        let body = format!("VARIABLE f\nInit == f = [i \\in 1..2 |-> 0]\nNext == {next}");
        assert_outcome(&body, BEHAVIOR, expected);
    }
}

#[test]
fn an_invariant_that_lists_the_integers_is_an_error() {
    for (invariant, expected) in [
        (r"\A n \in Nat : n >= 0", NotEnumerable),
        (r"\E n \in Nat : n = 5", NotEnumerable),
        (r"(CHOOSE n \in Nat : n > 3) = 4", NotEnumerable),
        (r"\E p \in Nat \X {1} : TRUE", NotEnumerable),
        (r"\E n \in Nat \cup {-1} : TRUE", NotEnumerable),
        (r"\A f \in [{1} -> Nat] : TRUE", NotEnumerable),
        (r"\A n \in Nat \cap 0..5 : n < 9", States(1)),
        (r"5 \in Nat /\ -5 \notin Nat /\ 1000 \in Nat", States(1)),
        (r"5 \in {n \in Nat : n > 3}", States(1)),
        (r"<<1, 2>> \in Seq(Nat)", States(1)),
        (r"[i \in 1..2 |-> i] \in [1..2 -> Nat]", States(1)),
        (r"[n \in Nat |-> n + 1][4] = 5", States(1)),
        (r"~IsFiniteSet(Nat) /\ 1..3 \subseteq Nat", States(1)),
        (r"TRUE \/ \A n \in Nat : FALSE", States(1)),
        (r"ENABLED (x' \in Nat /\ UNCHANGED x)", NotEnumerable),
    ] {
        let body = format!("VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {invariant}");
        assert_outcome(&body, &format!("{BEHAVIOR}INVARIANT Inv\n"), expected);
    }
}

#[test]
fn a_replaced_set_of_integers_is_listed() {
    let body = "VARIABLE x\nSmall == 0..3\nInit == x \\in Nat\nNext == \\E n \\in Nat : x' = n\n\
                Inv == \\A n \\in Nat : n < 4";
    let cfg = format!("{BEHAVIOR}INVARIANT Inv\n");
    assert_outcome(body, &cfg, NotEnumerable);
    for replacement in ["Nat <- Small", "Nat = {0, 1, 2, 3}"] {
        assert_outcome(body, &format!("{cfg}CONSTANT {replacement}\n"), States(4));
    }
}

/// The directive that asked for this behavior has no effect, and turning it off warns.
#[test]
fn symbolic_integers_cannot_be_turned_off() {
    for (directive, warnings) in [
        ("", 0),
        ("SYMBOLIC_INTEGERS TRUE\n", 0),
        ("SYMBOLIC_INTEGERS FALSE\n", 1),
    ] {
        let source = "---- MODULE Case ----\nEXTENDS Integers\nVARIABLE x\nInit == x \\in Nat\n\
                      Next == UNCHANGED x\n====\n";
        let cfg = format!("{BEHAVIOR}{directive}");
        let given = apply_config(
            &parse_cfg(&cfg).expect("the cfg parses"),
            &mut parse(source).expect("the spec parses"),
            &mut Env::new(),
            &mut CheckerConfig::default(),
            &[],
            &[],
            false,
        )
        .expect("the cfg applies");
        let given = given
            .iter()
            .filter(|warning| warning.contains("symbolic integers cannot be turned off"));
        assert_eq!(given.count(), warnings, "{directive}");
        assert_outcome(
            "VARIABLE x\nInit == x \\in Nat\nNext == UNCHANGED x",
            &cfg,
            NotEnumerable,
        );
    }
}
