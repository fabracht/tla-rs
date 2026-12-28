use std::process::Command;

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
const STATES: &str = "3 states generated, 2 distinct states found";

/// A debug build evaluates `Next` again for each successor, except when that can be observed.
/// The register that a guard sets shows it: with one evaluation more, `Inv` is violated (#490).
#[test]
fn a_guard_that_sets_a_register_is_evaluated_once() {
    let counted = "TLCSet(1, TLCGet(1) + 1)";
    let infix = format!("a ++ b == {counted} /\\ a = b");
    let inner = format!("EXTENDS Naturals, TLC\nHelper == {counted}");
    for (name, definitions, guard) in [
        ("infix", infix.as_str(), "x ++ x"),
        ("instance", "I == INSTANCE Middle", "I!Guard"),
    ] {
        let dir = std::env::temp_dir().join(format!("tla_observed_guards_{name}"));
        std::fs::create_dir_all(&dir).unwrap();
        let root = format!(
            "EXTENDS Naturals, TLC\nVARIABLE x\n{definitions}\n\
             Init == x = 0 /\\ TLCSet(1, 0)\nNext == ({guard}) /\\ x' = (x + 1) % 2\n\
             Inv == TLCGet(1) <= 1"
        );
        for (module, text) in [
            ("Inner", inner.as_str()),
            ("Middle", "EXTENDS Inner\nGuard == Helper /\\ TRUE"),
            ("Root", root.as_str()),
        ] {
            let text = format!("---- MODULE {module} ----\n{text}\n====\n");
            std::fs::write(dir.join(format!("{module}.tla")), text).unwrap();
        }
        std::fs::write(dir.join("Root.cfg"), CFG).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg("Root.tla")
            .current_dir(&dir)
            .output()
            .unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        let text = String::from_utf8_lossy(&output.stdout);
        assert_eq!(output.status.code(), Some(0), "{name}: {text}");
        assert!(text.contains(STATES), "{name}: {text}");
    }
}
