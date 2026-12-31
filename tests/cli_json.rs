use std::process::Command;

fn json_stdout(args: &[&str]) -> serde_json::Value {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .args(args)
        .output()
        .unwrap_or_else(|e| panic!("failed to run tla {args:?}: {e}"));
    let stdout = String::from_utf8_lossy(&output.stdout);
    serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("stdout of tla {args:?} is not JSON ({e}):\n{stdout}"))
}

#[test]
fn json_output_of_a_passing_run_is_only_the_json_object() {
    let report = json_stdout(&["test_cases/counter_with_guards.tla", "--json"]);
    assert_eq!(report["status"], "ok", "{report}");
}

#[test]
fn verbose_json_output_with_a_cfg_is_only_the_json_object() {
    let report = json_stdout(&["test_cases/official/TwoPhase.tla", "--json", "-v"]);
    assert_eq!(report["status"], "ok", "{report}");
}

#[test]
fn json_output_of_a_violation_is_only_the_json_object() {
    let report = json_stdout(&["test_cases/official/DieHard.tla", "--json"]);
    assert_eq!(report["status"], "invariant_violation", "{report}");
}

/// `\A n \in Nat : P` is TLC's error in every output, and `--symbolic-integers`, which
/// earlier versions needed for it, is still accepted.
#[test]
fn a_quantifier_over_nat_is_an_error_with_and_without_json() {
    let spec = "test_cases/bounded_integers/bounded_nat_quantifier.tla";
    for args in [
        &[spec][..],
        &[spec, "--json"],
        &[spec, "--symbolic-integers"],
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .args(args)
            .output()
            .unwrap_or_else(|e| panic!("failed to run tla {args:?}: {e}"));
        assert_eq!(output.status.code(), Some(75), "{args:?}");
        let shown = [output.stdout, output.stderr].concat();
        let shown = String::from_utf8_lossy(&shown);
        assert!(
            shown.contains("cannot enumerate the infinite set Nat"),
            "{args:?}: {shown}"
        );
    }
}

/// A run with `--json` on a folder of its own, which holds `spec` and, when it is not empty, `cfg`.
struct Failing<'a> {
    name: &'a str,
    spec: &'a str,
    cfg: &'a str,
    args: &'a [&'a str],
}

impl Failing<'_> {
    /// Whether the run ends with `status` and reports an error that has `error` in it.
    fn check(&self, status: i32, error: &str) {
        let name = self.name;
        let dir = std::env::temp_dir().join(format!("tla_cli_json_{}_{name}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("the folder is made");
        std::fs::write(dir.join("M.tla"), self.spec).expect("the spec is written");
        if !self.cfg.is_empty() {
            std::fs::write(dir.join("M.cfg"), self.cfg).expect("the cfg is written");
        }
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .current_dir(&dir)
            .args(["M.tla", "--json"])
            .args(self.args)
            .output()
            .expect("tla runs");
        std::fs::remove_dir_all(&dir).expect("the folder is removed");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let report: serde_json::Value = serde_json::from_str(&stdout)
            .unwrap_or_else(|e| panic!("stdout of {name} is not JSON ({e}):\n{stdout}"));
        assert_eq!(output.status.code(), Some(status), "{name}: {report}");
        assert_eq!(report["status"], "error", "{name}: {report}");
        let message = report["error"].as_str().unwrap_or_default();
        assert!(message.contains(error), "{name}: {report}");
        assert!(!output.stderr.is_empty(), "{name}: nothing on stderr");
    }
}

const GOOD: &str = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n";

/// A failure before the check is an object on standard output, with the exit code it has without
/// `--json` (#374).
#[test]
fn a_file_that_cannot_be_used_is_a_json_object() {
    let escape = GOOD.replace("x = 0", r#"x = "a\q""#);
    let run = |name, spec, cfg| Failing {
        name,
        spec,
        cfg,
        args: &[],
    };
    run("lexer", &escape, "").check(150, r"line 3, column 15: unknown escape `\q`");
    run("parser", "---- MODULE M\n", "").check(150, "the module is not closed");
    run("cfg_name", GOOD, "INIT Nope\nNEXT Next\n").check(151, "INIT definition 'Nope' not found");
    run("cfg_text", GOOD, "CHECK_DEADLOCK maybe\n").check(151, "error parsing M.cfg");
}

#[test]
fn a_wrong_option_is_a_json_object() {
    let run = |name, args| Failing {
        name,
        spec: GOOD,
        cfg: "",
        args,
    };
    run("config", &["--config", "none.cfg"]).check(151, "failed to read config none.cfg");
    run("constant", &["-c", "N"]).check(1, "--constant requires NAME=VALUE format");
    run("limit", &["--max-powerset", "many"]).check(1, "invalid value for --max-powerset");
    run("value", &["--max-states"]).check(1, "--max-states requires a value");
    run("option", &["--none"]).check(1, "unknown option: --none");
}

#[test]
fn a_failure_without_json_leaves_standard_output_empty() {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("none.tla")
        .output()
        .expect("tla runs");
    assert_eq!(output.status.code(), Some(150));
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).starts_with("failed to read none.tla"));
}
