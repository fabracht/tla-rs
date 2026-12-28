use std::process::Command;

const HOLDS: i32 = 0;
const PROPERTY_VIOLATED: i32 = 13;

const MODULE: &str = r"EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 1)
Up == x < 3 /\ x' = TLCGet(1) /\ x' > x /\ TLCSet(1, 3)
Reset == x = 3 /\ x' = 0
Other == x < 3 /\ x' = x + 1 /\ x' = TLCGet(1)
Once == x = 0 /\ TLCGet(1) = 1 /\ x' = 1 /\ TLCSet(1, 2)
From(i) == Up /\ x' >= i
---- MODULE Inner ----
EXTENDS Integers, TLC
VARIABLE v
Rises == v < 3 /\ v' = TLCGet(1) /\ v' > v /\ TLCSet(1, 3)
====
I == INSTANCE Inner WITH v <- x
Small == x # 1
Leaves == <>(x > 0)";

fn run(name: &str, engine: &str, next: &str, fair: &str, cfg: &str) -> (Option<i32>, String) {
    let dir = std::env::temp_dir().join(format!("tla_fair_register_actions_{name}_{engine}"));
    std::fs::create_dir_all(&dir).unwrap();
    let module = format!(
        "---- MODULE Root ----\n{MODULE}\nNext == {next}\n\
         Spec == Init /\\ [][Next]_x /\\ {fair}\n====\n"
    );
    let cfg = format!("SPECIFICATION Spec\nPROPERTY Leaves\nCHECK_DEADLOCK FALSE\n{cfg}");
    std::fs::write(dir.join("Root.tla"), module).unwrap();
    std::fs::write(dir.join("Root.cfg"), cfg).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .args(["Root.tla", "--liveness-engine", engine])
        .current_dir(&dir)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let text = [output.stdout, output.stderr].concat();
    (
        output.status.code(),
        String::from_utf8_lossy(&text).into_owned(),
    )
}

/// `Up` leaves `x = 0` in the search, where register 1 holds 1, and not when it is evaluated
/// after the search, where the register holds 3 (#827).
#[test]
fn a_step_taken_through_a_fair_action_shows_it_enabled() {
    for (name, next, fair, expected) in [
        ("whole", "Up", "Up", HOLDS),
        ("next", r"Up \/ Reset", "Next", HOLDS),
        ("disjunct", r"Up \/ Reset", "Up", HOLDS),
        (
            "two_of_three",
            r"Up \/ Reset \/ Other",
            r"Up \/ Other",
            HOLDS,
        ),
        (
            "unnamed",
            r"(x < 3 /\ x' = TLCGet(1) /\ x' > x /\ TLCSet(1, 3)) \/ Reset",
            r"x < 3 /\ x' = TLCGet(1) /\ x' > x /\ TLCSet(1, 3)",
            HOLDS,
        ),
        ("another", r"Up \/ Reset", "Other", PROPERTY_VIOLATED),
        ("other_disjunct", r"Up \/ Reset", "Reset", PROPERTY_VIOLATED),
    ] {
        for engine in ["tableau", "legacy"] {
            let (code, text) = run(name, engine, next, &format!("WF_x({fair})"), "");
            assert_eq!(code, Some(expected), "{name} {engine}: {text}");
        }
    }
}

/// `Up` is enabled in `x = 0` also when the search has left that state, now with `x' = 3`, and
/// `Once` is not, so nothing makes it happen, as in TLC, which evaluates a fair action when it
/// has found the successors of a state.
#[test]
fn a_fair_action_is_evaluated_with_the_registers_its_state_left() {
    let up_or_reset = r"Up \/ Reset";
    for (name, next, fair, cfg, expected) in [
        ("once", "Once", "WF_x(Once)", "", PROPERTY_VIOLATED),
        ("once_strong", "Once", "SF_x(Once)", "", PROPERTY_VIOLATED),
        ("subscript", up_or_reset, "WF_(x > 1)(Up)", "", HOLDS),
        ("label", r"up :: Up \/ Reset", "WF_x(Up)", "", HOLDS),
        (
            "witness",
            r"\E i \in {1} : From(i)",
            "WF_x(From(1))",
            "",
            HOLDS,
        ),
        ("instance", r"I!Rises \/ Reset", "WF_x(I!Rises)", "", HOLDS),
        (
            "constraint",
            up_or_reset,
            "WF_x(Up)",
            "CONSTRAINT Small\n",
            HOLDS,
        ),
    ] {
        for engine in ["tableau", "legacy"] {
            let (code, text) = run(name, engine, next, fair, cfg);
            assert_eq!(code, Some(expected), "{name} {engine}: {text}");
        }
    }
}

/// `Rises` is enabled by the register that the invariant sets, also in the search for the
/// states that the `VIEW` leaves out (#806).
#[test]
fn an_invariant_sets_a_register_under_a_view() {
    let module = r"---- MODULE Root ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0 /\ TLCSet(1, 0)
Sets == TLCSet(1, 1)
SetsAndFails == TLCSet(1, 1) /\ (x = 1 \/ y = 0)
Rises == x = 0 /\ TLCGet(1) = 1 /\ x' = 1 /\ y' = 1 - y
Next == Rises \/ (x' = x /\ y' = 1 - y)
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Rises)
Reaches == <>(x = 1)
Stays == <>(x = 2)
Shown == x
====
";
    for (invariant, property, expected) in [
        ("Sets", "Reaches", HOLDS),
        ("SetsAndFails", "Reaches", HOLDS),
        ("Sets", "Stays", PROPERTY_VIOLATED),
    ] {
        let dir = std::env::temp_dir().join(format!("tla_view_registers_{invariant}_{property}"));
        std::fs::create_dir_all(&dir).unwrap();
        let cfg = format!(
            "SPECIFICATION Spec\nINVARIANT {invariant}\nPROPERTY {property}\nVIEW Shown\nCHECK_DEADLOCK FALSE\n"
        );
        std::fs::write(dir.join("Root.tla"), module).unwrap();
        std::fs::write(dir.join("Root.cfg"), cfg).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg("Root.tla")
            .current_dir(&dir)
            .output()
            .unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        let text = String::from_utf8_lossy(&output.stdout);
        assert_eq!(output.status.code(), Some(expected), "{invariant}: {text}");
    }
}
