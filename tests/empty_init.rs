use std::path::Path;
use std::process::Command;

struct Run {
    status: Option<i32>,
    stdout: String,
    stderr: String,
}

const WARNING: &str = "Warning: no state satisfies Init";

fn check(name: &str, engine: &str, directives: &str, arguments: &[&str]) -> Run {
    check_cfg(name, engine, &format!("NEXT Next\n{directives}"), arguments)
}

fn check_cfg(name: &str, engine: &str, directives: &str, arguments: &[&str]) -> Run {
    let cfg = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("empty_init_{name}.cfg"));
    std::fs::write(&cfg, format!("CONSTANT N = 3\n{directives}\n")).unwrap();
    run("test_cases/empty_init/Empty.tla", &cfg, engine, arguments)
}

fn run(spec: &str, cfg: &Path, engine: &str, arguments: &[&str]) -> Run {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .env("TLA_ENGINE", engine)
        .arg(spec)
        .arg("--config")
        .arg(cfg)
        .args(arguments)
        .output()
        .expect("tla runs");
    Run {
        status: output.status.code(),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

#[test]
fn a_specification_without_behaviors_passes_with_a_warning() {
    for (name, directives) in [
        ("no_member", "INIT NoMember"),
        ("contradiction", "INIT Contradiction"),
        ("false_guard", "INIT FalseGuard"),
        ("invariant", "INIT NoMember\nINVARIANT Within"),
        ("liveness", "INIT NoMember\nPROPERTY Reached"),
        ("initial_property", "INIT NoMember\nPROPERTY StartsAtFive"),
        ("postcondition", "INIT NoMember\nPOSTCONDITION NoState"),
        ("search_data", "INIT ByLevel"),
    ] {
        let run = check(name, "walker", directives, &[]);
        assert_eq!(run.status, Some(0), "{name}: {}", run.stderr);
        assert!(run.stderr.contains(WARNING), "{name}: {}", run.stderr);
        assert!(
            run.stdout
                .contains("0 states generated, 0 distinct states found"),
            "{name}: {}",
            run.stdout
        );
    }
}

#[test]
fn a_postcondition_is_checked_without_states() {
    let run = check(
        "false_postcondition",
        "walker",
        "INIT NoMember\nPOSTCONDITION OneState",
        &[],
    );
    assert_eq!(run.status, Some(10), "{}{}", run.stdout, run.stderr);
    assert!(run.stderr.contains(WARNING), "{}", run.stderr);
}

#[test]
fn an_init_that_may_have_states_is_an_error() {
    for (name, engine, init) in [
        ("inference", "inference", "NoMember"),
        ("constant", "walker", "ConstantFalse"),
    ] {
        let run = check(name, engine, &format!("INIT {init}"), &[]);
        assert_eq!(run.status, Some(255), "{name}: {}", run.stdout);
        assert!(
            run.stderr.contains("no initial states found"),
            "{name}: {}",
            run.stderr
        );
        assert!(!run.stderr.contains(WARNING), "{name}: {}", run.stderr);
    }
}

/// `x \in Nat /\ x > 1000` has initial states, which cannot be listed.
#[test]
fn an_init_that_draws_from_nat_is_an_error() {
    for engine in ["walker", "inference"] {
        let run = check(&format!("nat_{engine}"), engine, "INIT DrawnFromNat", &[]);
        assert_eq!(run.status, Some(75), "{engine}: {}", run.stdout);
        assert!(
            run.stderr.contains("cannot enumerate the infinite set Nat"),
            "{engine}: {}",
            run.stderr
        );
    }
}

/// TLC evaluates a conjunct of the `SPECIFICATION` that is the name of a constant.
#[test]
fn a_false_constant_conjunct_of_the_specification_is_an_error() {
    for (spec, conjunct) in [
        ("Trivial", "ConstantFalse"),
        ("Nested", "ConstantFalse"),
        ("NestedRight", "ConstantFalse"),
        ("Listed", "ConstantFalse"),
        ("OfInstance", "OtherModule!Exceeded"),
        ("BeforeFairness", "ConstantFalse"),
        ("UnderLabel", "ConstantFalse"),
        ("ThenList", "ConstantFalse"),
        ("InList", "ConstantFalse"),
        ("ThenDisjuncts", "ConstantFalse"),
        ("ListThenLeft", "ConstantFalse"),
        ("LiteralInside", "FALSE"),
        ("BesideLabel", "ConstantFalse"),
        ("BesideInequality", "ConstantFalse"),
        ("BesideInfix", "ConstantFalse"),
    ] {
        for engine in ["walker", "inference"] {
            let name = format!("{spec}_{engine}");
            let run = check_cfg(&name, engine, &format!("SPECIFICATION {spec}"), &[]);
            assert_eq!(run.status, Some(151), "{name}: {}", run.stdout);
            let error = format!("the spec is trivially false because {conjunct} is false");
            assert!(run.stderr.contains(&error), "{name}: {}", run.stderr);
        }
    }
    for spec in ["Spec", "Running", "FalseInsideInit", "OneDisjunct"] {
        let run = check_cfg(spec, "walker", &format!("SPECIFICATION {spec}"), &[]);
        assert_eq!(run.status, Some(0), "{spec}: {}", run.stderr);
        assert!(run.stderr.contains(WARNING), "{spec}: {}", run.stderr);
    }
}

/// TLC names what a replaced conjunct is written as, and leaves an expression for the
/// search.
#[test]
fn a_conjunct_the_cfg_replaces_is_reported_when_it_is_a_name_or_a_value() {
    for (replacement, reported) in [
        ("Holds = FALSE", Some("Holds")),
        ("Holds <- AlsoFalse", Some("FALSE")),
        ("Holds <- Conjoined", Some("ConstantFalse")),
        ("Holds <- WithVariable", None),
        ("Holds <- Valued Valued = FALSE", Some("Holds")),
        ("Holds <- ConstantFalse", None),
        ("Holds = TRUE", None),
    ] {
        let name = format!("replaced_{}", replacement.replace(' ', "_"));
        let directives = format!("SPECIFICATION Replaced\nCONSTANT {replacement}");
        let run = check_cfg(&name, "walker", &directives, &[]);
        match reported {
            Some(conjunct) => {
                assert_eq!(run.status, Some(151), "{name}: {}", run.stdout);
                let error = format!("the spec is trivially false because {conjunct} is false");
                assert!(run.stderr.contains(&error), "{name}: {}", run.stderr);
            }
            None => {
                assert_eq!(run.status, Some(0), "{name}: {}", run.stderr);
                assert!(run.stderr.contains(WARNING), "{name}: {}", run.stderr);
            }
        }
    }
}

#[test]
fn a_replaced_constant_is_reported_in_a_module_without_variables() {
    for (replacement, status) in [
        ("False", Some(151)),
        ("NamesFalse", Some(151)),
        ("Both", Some(151)),
        ("Exceeds", Some(0)),
        ("Twice", Some(151)),
        ("Mutual", Some(151)),
    ] {
        let name = format!("empty_init_constant_{replacement}.cfg");
        let cfg = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
        let others: String = ('D'..='M')
            .map(|constant| match replacement {
                "Mutual" => format!("CONSTANT {constant} <- Mutual\n"),
                _ => format!("CONSTANT {constant} = TRUE\n"),
            })
            .collect();
        let directives = format!("SPECIFICATION Spec\nCONSTANT C <- {replacement}\n{others}");
        std::fs::write(&cfg, directives).unwrap();
        let run = run("test_cases/empty_init/Constants.tla", &cfg, "walker", &[]);
        assert_eq!(run.status, status, "{replacement}: {}", run.stderr);
    }
}

#[test]
fn a_list_of_disjuncts_in_the_specification_leaves_its_states() {
    let directives = "SPECIFICATION WithDisjuncts\nCHECK_DEADLOCK FALSE";
    let run = check_cfg("with_disjuncts", "walker", directives, &[]);
    assert_eq!(run.status, Some(0), "{}", run.stderr);
    assert!(
        run.stdout.contains("3 distinct states found"),
        "{}",
        run.stdout
    );
}

#[test]
fn a_cfg_value_for_a_variable_is_ignored() {
    for engine in ["walker", "inference"] {
        let directives = "INIT StartsAtFive\nCONSTANT x = 99\nCHECK_DEADLOCK FALSE";
        let run = check(&format!("variable_{engine}"), engine, directives, &[]);
        assert_eq!(run.status, Some(0), "{}", run.stderr);
        assert!(
            run.stdout.contains("1 distinct states found"),
            "{}",
            run.stdout
        );
        assert!(
            run.stderr
                .contains("the cfg gives a value to 'x', which is a variable"),
            "{}",
            run.stderr
        );
    }
}

#[test]
fn a_command_line_value_for_a_variable_does_not_pass() {
    let run = check(
        "command_line",
        "walker",
        "INIT StartsAtFive",
        &["-c", "x=99"],
    );
    assert_eq!(run.status, Some(255), "{}", run.stdout);
}

#[test]
fn a_constraint_that_excludes_every_initial_state_is_not_an_empty_init() {
    let run = check(
        "constraint",
        "walker",
        "INIT StartsAtFive\nCONSTRAINT Within\nCHECK_DEADLOCK FALSE",
        &[],
    );
    assert_eq!(run.status, Some(0), "{}", run.stderr);
    assert!(!run.stderr.contains(WARNING), "{}", run.stderr);
}

#[test]
fn json_output_keeps_the_warning_apart() {
    let run = check("json", "walker", "INIT NoMember", &["--json"]);
    assert_eq!(run.status, Some(0), "{}", run.stderr);
    assert!(run.stdout.contains("\"status\": \"ok\""), "{}", run.stdout);
    assert!(run.stderr.contains(WARNING), "{}", run.stderr);
}

#[test]
fn a_sweep_warns_for_the_value_without_states() {
    let run = check(
        "sweep",
        "walker",
        "INIT FalseGuard\nCHECK_DEADLOCK FALSE",
        &["--sweep", "N=3;6"],
    );
    assert_eq!(run.status, Some(0), "{}", run.stderr);
    assert_eq!(run.stderr.matches(WARNING).count(), 1, "{}", run.stderr);
}

/// In a module without variables too, a conjunction inside a list item or parentheses is split
/// (#695).
#[test]
fn a_nested_false_conjunct_is_reported_in_a_module_without_variables() {
    for specification in ["Listed", "ListedByWord", "Parenthesized"] {
        let name = format!("empty_init_nested_{specification}.cfg");
        let cfg = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
        let constants: String = ('C'..='M')
            .map(|constant| format!("CONSTANT {constant} = TRUE\n"))
            .collect();
        std::fs::write(&cfg, format!("SPECIFICATION {specification}\n{constants}")).unwrap();
        let run = run("test_cases/empty_init/Constants.tla", &cfg, "walker", &[]);
        assert_eq!(run.status, Some(151), "{specification}: {}", run.stdout);
        let error = "the spec is trivially false because Exceeds is false";
        assert!(
            run.stderr.contains(error),
            "{specification}: {}",
            run.stderr
        );
    }
}
