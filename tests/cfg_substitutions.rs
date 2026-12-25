use std::process::Command;

const ROOT: &str = "---- MODULE Root ----\nEXTENDS Naturals, TLC\nCONSTANTS N, K\nVARIABLE x\n\
    Base == 1\nX == 5\nD == 2\nInit == x = 0\nNext == UNCHANGED x\n\
    Shown == PrintT(<<\"shown\", Base, X, 3 \\in N, K>>)\n====\n";

/// The exit code and the output of `tla` for [`ROOT`] with `constants` in its cfg.
fn run(name: &str, constants: &[&str], arguments: &[&str]) -> (Option<i32>, String) {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("cfg_{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Root.tla"), ROOT).unwrap();
    let directives: String = constants
        .iter()
        .map(|constant| format!("CONSTANT {constant}\n"))
        .collect();
    let behavior = "INIT Init\nNEXT Next\nINVARIANT Shown\n";
    std::fs::write(dir.join("Root.cfg"), format!("{directives}{behavior}")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("Root.tla")
        .args(arguments)
        .current_dir(&dir)
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output.status.code(), text)
}

/// Whether `output` has the tuple that [`ROOT`] prints, with `values`, in any letter case.
fn shows(output: &str, values: &str) -> bool {
    let printed = format!("<<\"shown\", {values}>>").to_lowercase();
    output.to_lowercase().contains(&printed)
}

/// A name on the right of one `<-` and on the left of another is TLC's error, in either
/// order of the lines, also when the two form a cycle (#332).
#[test]
fn a_chain_of_substitutions_is_an_error() {
    for (name, first, second, target) in [
        ("chain", "Base <- X", "X <- D", "X"),
        ("chain_reversed", "X <- D", "Base <- X", "X"),
        ("constant_chain", "Base <- K", "K <- D", "K"),
        ("built_in_chain", "Nat <- X", "X <- D", "X"),
        ("cycle", "Base <- X", "X <- Base", "X"),
        ("own_name", "K = 1", "Base <- Base", "Base"),
    ] {
        let (code, output) = run(name, &["N = {3}", first, second], &[]);
        assert_eq!(code, Some(151), "{name}: {output}");
        let error = format!("'{target}' is itself replaced by a substitution of the cfg");
        assert!(output.contains(&error), "{name}: {output}");
    }
}

/// A constant given on the command line is not replaced, so it can be a target.
#[test]
fn a_constant_of_the_command_line_ends_a_chain() {
    let constants = ["N = {3}", "Base <- K", "K <- D"];
    let (code, output) = run("command_line", &constants, &["-c", "K=8"]);
    assert_eq!(code, Some(0), "{output}");
    assert!(shows(&output, "8, 5, TRUE, 8"), "{output}");
}

/// A constant can be replaced by a built-in set, also one the spec does not import, and by
/// another constant, and the last of two substitutions of an operator holds, as in TLC.
#[test]
fn a_constant_takes_a_built_in_set_or_another_constant() {
    for (name, constants, shown) in [
        (
            "naturals",
            ["N <- Nat", "K = 8", "Base <- D"],
            "2, 5, TRUE, 8",
        ),
        (
            "integers",
            ["N <- Int", "K = 8", "Base <- D"],
            "2, 5, TRUE, 8",
        ),
        (
            "booleans",
            ["N = {}", "K <- BOOLEAN", "Base <- D"],
            "2, 5, FALSE, {FALSE, TRUE}",
        ),
        (
            "constant",
            ["N = {3}", "K <- N", "Base <- D"],
            "2, 5, TRUE, {3}",
        ),
        (
            "twice",
            ["Base <- X", "Base <- D", "N = {3}\nCONSTANT K = 8"],
            "2, 5, TRUE, 8",
        ),
    ] {
        let (code, output) = run(name, &constants, &[]);
        assert_eq!(code, Some(0), "{name}: {output}");
        assert!(shows(&output, shown), "{name}: {output}");
    }
}
