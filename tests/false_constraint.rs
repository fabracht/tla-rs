use std::path::Path;
use std::process::Command;

/// The exit status and the output of a check with `directive` in the cfg.
fn check(directive: &str, engine: &str) -> (Option<i32>, String) {
    let name = format!("false_{}_{engine}.cfg", directive.replace(' ', "_"));
    let cfg = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let directives =
        "INIT Init\nNEXT Next\nCONSTANT N = 3\nCONSTANT Level <- Current\nCHECK_DEADLOCK FALSE";
    std::fs::write(&cfg, format!("{directives}\n{directive}\n")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .env("TLA_ENGINE", engine)
        .arg("test_cases/empty_init/Constrained.tla")
        .arg("--config")
        .arg(&cfg)
        .output()
        .expect("tla runs");
    let text = [output.stdout, output.stderr].concat();
    (
        output.status.code(),
        String::from_utf8_lossy(&text).into_owned(),
    )
}

#[test]
fn a_constraint_that_is_the_constant_false_is_an_error() {
    for engine in ["walker", "inference"] {
        for (directive, kind) in [
            ("CONSTRAINT False", "constraint"),
            ("ACTION_CONSTRAINT False", "action constraint"),
            ("CONSTRAINT Instanced", "constraint"),
            ("ACTION_CONSTRAINT Instanced", "action constraint"),
            ("CONSTRAINT InstancedOperator", "constraint"),
            ("CONSTRAINT SmallNat False", "constraint"),
        ] {
            let (status, text) = check(directive, engine);
            assert_eq!(status, Some(151), "{directive}: {text}");
            let name = directive.rsplit(' ').next().unwrap();
            let error = format!("the {kind} {name} is equal to FALSE");
            assert!(text.contains(&error), "{directive}: {text}");
        }
    }
}

#[test]
fn a_constraint_that_is_true_or_no_constant_is_left_to_the_search() {
    for (directive, states) in [
        ("CONSTRAINT True", 3),
        ("ACTION_CONSTRAINT True", 3),
        ("CONSTRAINT AtStart", 0),
        ("CONSTRAINT Reading", 0),
        ("ACTION_CONSTRAINT Reading", 1),
        ("CONSTRAINT InstancedTrue", 3),
        ("CONSTRAINT InstancedReading", 3),
        ("CONSTRAINT InstancedLevel", 0),
        ("CONSTRAINT InstancedTwice", 3),
        ("CONSTRAINT Selecting", 3),
        ("CONSTRAINT Printing", 0),
        ("CONSTRAINT OverNat", 0),
    ] {
        let (status, text) = check(directive, "walker");
        assert_eq!(status, Some(0), "{directive}: {text}");
        let found = format!("{states} distinct states found");
        assert!(text.contains(&found), "{directive}: {text}");
    }
}

#[test]
fn a_constraint_on_a_constant_that_the_cfg_gives_the_level_is_left_to_the_search() {
    let (status, text) = check("CONSTRAINT AtLevel", "walker");
    assert_eq!(status, Some(0), "{text}");
}
