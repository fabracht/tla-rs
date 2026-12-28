use std::process::Command;

const HOLDS: i32 = 0;
const PROPERTY_VIOLATED: i32 = 13;

const MODULE: &str = r"EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 1)
Up == x < 3 /\ x' = TLCGet(1) /\ x' > x /\ TLCSet(1, 3)
Reset == x = 3 /\ x' = 0
Other == x < 3 /\ x' = x + 1 /\ x' = TLCGet(1)
Leaves == <>(x > 0)";

fn run(name: &str, engine: &str, next: &str, fair: &str) -> (Option<i32>, String) {
    let dir = std::env::temp_dir().join(format!("tla_fair_register_actions_{name}_{engine}"));
    std::fs::create_dir_all(&dir).unwrap();
    let module = format!(
        "---- MODULE Root ----\n{MODULE}\nNext == {next}\n\
         Spec == Init /\\ [][Next]_x /\\ WF_x({fair})\n====\n"
    );
    let cfg = "SPECIFICATION Spec\nPROPERTY Leaves\nCHECK_DEADLOCK FALSE\n";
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
            let (code, text) = run(name, engine, next, fair);
            assert_eq!(code, Some(expected), "{name} {engine}: {text}");
        }
    }
}
