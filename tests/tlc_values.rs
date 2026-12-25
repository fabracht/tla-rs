use std::path::Path;
use std::process::Command;

const ENGINES: [&str; 2] = ["walker", "inference"];

fn output_of(module: &str, directives: &str, engine: &str) -> (Option<i32>, String) {
    let name = format!("values_{module}_{directives}_{engine}.cfg").replace([' ', '\n'], "_");
    let cfg = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let text = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{directives}\n");
    std::fs::write(&cfg, text).expect("the cfg is written");
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(format!("test_cases/tlc_values/{module}.tla"))
        .arg("--config")
        .arg(&cfg)
        .env("TLA_ENGINE", engine)
        .output()
        .expect("tla runs");
    let printed = [output.stdout, output.stderr].concat();
    (
        output.status.code(),
        String::from_utf8_lossy(&printed).into_owned(),
    )
}

/// An `ACTION_CONSTRAINT` is evaluated at the level of the state the step leaves, and a
/// `CONSTRAINT` at that of the state it reaches, as in TLC.
#[test]
fn an_action_constraint_reads_the_level_of_the_state_the_step_leaves() {
    for engine in ENGINES {
        for (directive, distinct) in [("ACTION_CONSTRAINT Bound", 3), ("CONSTRAINT Bound", 2)] {
            let (status, printed) = output_of("Levels", directive, engine);
            assert_eq!(status, Some(0), "{engine} {directive}: {printed}");
            assert!(
                printed.contains(&format!(" {distinct} distinct states found")),
                "{engine} {directive}: {printed}"
            );
        }
    }
}

/// Also when the invariants are checked as the successors are generated, which an
/// invariant that prints asks for.
#[test]
fn a_view_reads_the_level_of_its_own_state() {
    for engine in ENGINES {
        for directives in [
            "VIEW Shown",
            "VIEW Shown\nACTION_CONSTRAINT Always",
            "VIEW Shown\nINVARIANT Printing",
        ] {
            let (status, printed) = output_of("Levels", directives, engine);
            assert_eq!(status, Some(0), "{engine} {directives}: {printed}");
            for (level, x) in [(1, 0), (2, 1), (3, 2), (4, 3)] {
                assert!(
                    printed.contains(&format!("<<\"level\", {level}, {x}>>")),
                    "{engine} {directives}: {printed}"
                );
            }
            assert_eq!(
                printed.matches("\"level\"").count(),
                4,
                "{engine} {directives}: {printed}"
            );
        }
    }
}

/// Nothing is an element of an empty set, whatever it can be compared with.
#[test]
fn a_value_of_another_kind_is_no_member_of_an_empty_set() {
    for engine in ENGINES {
        for invariant in [
            "Interval",
            "Field",
            "Item",
            "Difference",
            "IntervalDifference",
            "Intersection",
            "Included",
        ] {
            let (status, printed) =
                output_of("EmptySets", &format!("INVARIANT {invariant}"), engine);
            assert_eq!(status, Some(0), "{engine} {invariant}: {printed}");
        }
        for invariant in ["UnionOperand", "DifferenceOperand", "RecordPart"] {
            let (status, printed) =
                output_of("EmptySets", &format!("INVARIANT {invariant}"), engine);
            assert_eq!(status, Some(0), "{engine} {invariant}: {printed}");
            let evaluations = printed.matches("listed").count();
            assert_eq!(evaluations, 1, "{engine} {invariant}: {printed}");
        }
        for invariant in [
            "NotEmptyInterval",
            "NotEmptyDifference",
            "NotEmptyIntersection",
            "InfiniteDifference",
        ] {
            let (status, printed) =
                output_of("EmptySets", &format!("INVARIANT {invariant}"), engine);
            assert_eq!(status, Some(75), "{engine} {invariant}: {printed}");
            assert!(
                printed.contains("Attempted to c"),
                "{engine} {invariant}: {printed}"
            );
        }
    }
}

/// An interval that TLC would not list is not listed either: the value is reported as no
/// integer at once.
#[test]
fn a_large_set_is_not_built_to_find_that_it_is_not_empty() {
    for engine in ["walker", "inference"] {
        for invariant in ["LargeIntersection", "LargeDefinition", "LargeRest"] {
            let (status, printed) =
                output_of("EmptySets", &format!("INVARIANT {invariant}"), engine);
            assert_eq!(status, Some(75), "{engine} {invariant}: {printed}");
            assert!(
                printed.contains("Attempted to check if the value: \"b\" is"),
                "{engine} {invariant}: {printed}"
            );
        }
    }
}
