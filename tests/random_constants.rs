//! A constant definition that makes a random choice has one value for the whole run, in the
//! states, the invariants and the properties, on both state engines, as in TLC 1.8.0.

use std::process::Command;

const PICKS: &str = "---- MODULE Picks ----
EXTENDS Integers, TLC
CONSTANT n
Pick == RandomElement(1..n)
Twice == Pick * 2
====
";

const SHARED: &str = "---- MODULE Shared ----
EXTENDS Integers, TLC
Far == RandomElement(1..100000)
Large == 100000
====
";

/// `y` is `D` in every state, which is said by an invariant and by a property.
const USES: &str = r"Init == x = 0 /\ y = D
Next == x < 5 /\ x' = x + 1 /\ y' = D
Same == y = D /\ Also
Live == <>(y = D /\ x = 5)
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)";

/// Checks [`USES`] with `definitions`, which define `D` and `Also`, and returns what each
/// engine prints.
fn outputs(name: &str, definitions: &str, constants: &str) -> [String; 2] {
    ["walker", "inference"].map(|engine| {
        let dir = std::env::temp_dir().join(format!("tla_random_constants_{name}_{engine}"));
        std::fs::create_dir_all(&dir).unwrap();
        let root = format!(
            "---- MODULE Root ----\nEXTENDS Integers, TLC, Shared\nVARIABLES x, y\n\
             {definitions}\n{USES}\n====\n"
        );
        let cfg = format!(
            "SPECIFICATION Spec\nINVARIANT Same\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n{constants}\n"
        );
        for (file, text) in [
            ("Root.tla", root.as_str()),
            ("Root.cfg", &cfg),
            ("Picks.tla", PICKS),
            ("Shared.tla", SHARED),
        ] {
            std::fs::write(dir.join(file), text).unwrap();
        }
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg("Root.tla")
            .env("TLA_ENGINE", engine)
            .current_dir(&dir)
            .output()
            .unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        let text = String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned();
        assert_eq!(output.status.code(), Some(0), "{name} {engine}: {text}");
        let counts = "6 states generated, 6 distinct states found";
        assert!(text.contains(counts), "{name} {engine}: {text}");
        text
    })
}

#[test]
fn a_random_constant_has_one_value() {
    for (name, definitions) in [
        ("plain", "D == RandomElement(1..100000)\nAlso == TRUE"),
        (
            "used_by_another",
            "Z == RandomElement(1..100000)\nD == Z + 1\nC == D + Z\nAlso == D = Z + 1 /\\ C = Z * 2 + 1",
        ),
        (
            "through_an_operator",
            "Of(S) == RandomElement(S)\nD == Of(1..100000)\nAlso == D = D",
        ),
        ("extended", "D == Far\nAlso == D = Far"),
        (
            "of_an_extended_constant",
            "D == RandomElement(1..Large)\nAlso == TRUE",
        ),
    ] {
        outputs(name, definitions, "");
    }
}

#[test]
fn a_random_constant_of_an_instance_has_one_value() {
    for (name, definitions) in [
        (
            "named",
            "I == INSTANCE Picks WITH n <- 100000\nD == I!Twice\nAlso == D = I!Pick * 2",
        ),
        (
            "of_a_random_constant",
            "Z == RandomElement({50000, 100000})\nI == INSTANCE Picks WITH n <- Z\nD == I!Pick\nAlso == D <= Z",
        ),
        (
            "unnamed",
            "n == 100000\nINSTANCE Picks\nD == Twice\nAlso == D = Pick * 2",
        ),
    ] {
        outputs(name, definitions, "");
    }
}

/// The cfg replaces a constant by the definition: both have the same value.
#[test]
fn a_replaced_constant_has_the_value_of_the_definition() {
    outputs(
        "replaced",
        "CONSTANT c\nF == RandomElement(1..100000)\nD == c\nAlso == c = F",
        "CONSTANT c <- F",
    );
}

/// What a random constant prints is printed once.
#[test]
fn a_random_constant_is_evaluated_once() {
    let definitions =
        "D == IF PrintT(\"chosen\") THEN RandomElement(1..100000) ELSE 0\nAlso == TRUE";
    for text in outputs("prints", definitions, "") {
        assert_eq!(text.matches("\"chosen\"").count(), 1, "{text}");
    }
}
