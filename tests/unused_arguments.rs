use std::process::Command;

const HOLDS: i32 = 0;
const EVALUATION_FAILS: i32 = 75;

const INNER: &str = r"EXTENDS Integers
VARIABLE v
Second(a, b) == b
Through(a, b) == Second(a, b)
Pick(c, a, b) == IF c THEN a ELSE b
Named(a, b) == LET z == a IN b
Next(a) == a + 1";

/// The exit code and output of `tla` with `engine` for a module whose `Next` gives `x` the value
/// `next`, after `y` has its next value 0.
fn run(name: &str, engine: &str, next: &str) -> (Option<i32>, String) {
    let dir = std::env::temp_dir().join(format!("tla_unused_arguments_{name}_{engine}"));
    std::fs::create_dir_all(&dir).unwrap();
    let inner = format!("---- MODULE Inner ----\n{INNER}\n====\n");
    let root = format!(
        "---- MODULE Root ----\nEXTENDS Integers\nVARIABLES x, y\n\
         I == INSTANCE Inner WITH v <- x\nP(k) == INSTANCE Inner WITH v <- x\n\
         Init == x = 0 /\\ y = 0\nNext == y' = 0 /\\ x' = {next}\n====\n"
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    std::fs::write(dir.join("Inner.tla"), inner).unwrap();
    std::fs::write(dir.join("Root.tla"), root).unwrap();
    std::fs::write(dir.join("Root.cfg"), cfg).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("Root.tla")
        .env("TLA_ENGINE", engine)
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

/// `4 \div y'` has no value when `y'` is 0. That is an error only where the operator of the
/// instance uses its argument (#828).
#[test]
fn an_argument_without_a_value_is_an_error_where_it_is_used() {
    for (name, next, expected) in [
        ("unused", r"I!Second(4 \div y', 1)", HOLDS),
        ("with_parameter", r"P(1)!Second(4 \div y', 1)", HOLDS),
        ("passed_on", r"I!Through(4 \div y', 1)", HOLDS),
        ("other_branch", r"I!Pick(y' # 0, 4 \div y', 1)", HOLDS),
        ("local_definition", r"I!Named(4 \div y', 1)", HOLDS),
        ("used", r"I!Next(4 \div y')", EVALUATION_FAILS),
        (
            "used_branch",
            r"I!Pick(y' = 0, 4 \div y', 1)",
            EVALUATION_FAILS,
        ),
    ] {
        for engine in ["walker", "inference"] {
            let (code, text) = run(name, engine, next);
            assert_eq!(code, Some(expected), "{name} {engine}: {text}");
            let reports_division = text.contains("division by zero");
            assert_eq!(reports_division, expected == EVALUATION_FAILS, "{text}");
        }
    }
}
