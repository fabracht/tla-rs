use std::path::Path;
use std::process::Command;

/// The exit status and the output of a check with `directive` in the cfg.
fn check(directive: &str, engine: &str) -> (Option<i32>, String) {
    check_from("Init", directive, engine)
}

/// `check` with the initial predicate `init`.
fn check_from(init: &str, directive: &str, engine: &str) -> (Option<i32>, String) {
    let constants = "CONSTANT N = 3\nCONSTANT Level <- Current\nCONSTANT Shown <- Announced\nCONSTANT Unending <- EveryUp";
    let directives = format!("INIT {init}\nNEXT Next\n{constants}\nCHECK_DEADLOCK FALSE");
    let name = format!("{init}_{directive}_{engine}");
    run(
        "Constrained",
        &name,
        &format!("{directives}\n{directive}\n"),
        engine,
    )
}

fn run(module: &str, name: &str, directives: &str, engine: &str) -> (Option<i32>, String) {
    let name = format!("false_{}.cfg", name.replace([' ', '\n'], "_"));
    let cfg = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&cfg, directives).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .env("TLA_ENGINE", engine)
        .arg(format!("test_cases/empty_init/{module}.tla"))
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
            ("CONSTRAINT Subsets", "constraint"),
            ("ACTION_CONSTRAINT Subsets", "action constraint"),
            ("INVARIANT Negative\nCONSTRAINT Subsets", "constraint"),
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
fn a_small_constraint_with_a_label_is_judged_before_the_search() {
    let (status, text) = check_from("OneState", "ACTION_CONSTRAINT Labeled", "walker");
    assert_eq!(status, Some(151), "{text}");
}

#[test]
fn a_constraint_that_is_true_or_no_constant_is_left_to_the_search() {
    for (directive, states) in [
        ("CONSTRAINT True", 3),
        ("ACTION_CONSTRAINT True", 3),
        ("CONSTRAINT Started", 3),
        ("CONSTRAINT Reading", 0),
        ("ACTION_CONSTRAINT Reading", 1),
        ("CONSTRAINT InstancedTrue", 3),
        ("CONSTRAINT InstancedReading", 3),
        ("CONSTRAINT InstancedLevel", 3),
        ("CONSTRAINT InstancedTwice", 3),
        ("CONSTRAINT Selecting", 3),
        ("CONSTRAINT Printing", 0),
    ] {
        let (status, text) = check(directive, "walker");
        assert_eq!(status, Some(0), "{directive}: {text}");
        let found = format!("{states} distinct states found");
        assert!(text.contains(&found), "{directive}: {text}");
    }
}

#[test]
fn a_constraint_that_enumerates_nat_is_an_error_of_the_search() {
    for engine in ["walker", "inference"] {
        let (status, text) = check("CONSTRAINT OverNat", engine);
        assert_eq!(status, Some(75), "{text}");
        assert!(
            text.contains("cannot enumerate the infinite set Nat"),
            "{text}"
        );
    }
}

#[test]
fn a_constraint_on_a_constant_that_the_cfg_gives_the_level_is_left_to_the_search() {
    let (status, text) = check("CONSTRAINT AtLevel", "walker");
    assert_eq!(status, Some(0), "{text}");
}

#[test]
fn a_constraint_the_search_does_not_reach_is_not_evaluated() {
    for (init, directive, engine, states) in [
        ("Init", "CONSTRAINT Reading Endless", "walker", 0),
        ("Init", "CONSTRAINT Reading Endless", "inference", 0),
        ("OneState", "ACTION_CONSTRAINT Endless", "walker", 1),
        ("OneState", "ACTION_CONSTRAINT EndlessByName", "walker", 1),
        ("OneState", "ACTION_CONSTRAINT Range", "walker", 1),
        ("OneState", "ACTION_CONSTRAINT InUnending", "walker", 1),
        ("OneState", "ACTION_CONSTRAINT Endless", "inference", 1),
        ("NoState", "CONSTRAINT Endless", "walker", 0),
        ("NoState", "CONSTRAINT OverNat", "walker", 0),
        ("NoState", "ACTION_CONSTRAINT SmallNat", "walker", 0),
    ] {
        let (status, text) = check_from(init, directive, engine);
        assert_eq!(status, Some(0), "{init}, {directive}: {text}");
        let found = format!("{states} distinct states found");
        assert!(text.contains(&found), "{init}, {directive}: {text}");
    }
}

#[test]
fn a_replaced_constant_is_not_printed_again_for_a_false_constraint() {
    let (status, text) = check("CONSTRAINT Fewer", "walker");
    assert_eq!(status, Some(151), "{text}");
    assert_eq!(text.matches("[Print] \"announced\"").count(), 1, "{text}");
}

#[test]
fn a_false_conjunct_of_an_instance_with_parameters_is_an_error_without_variables() {
    let (status, text) = run(
        "WithoutVariables",
        "without_variables",
        "SPECIFICATION Spec\n",
        "walker",
    );
    assert_eq!(status, Some(151), "{text}");
    let error = "the spec is trivially false because Above is false";
    assert!(text.contains(error), "{text}");
}

fn check_module(name: &str, definition: &str, directives: &str) -> (Option<i32>, String) {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&folder).unwrap();
    let module = format!(
        "---- MODULE Counter ----\nEXTENDS Integers, TLC\nCONSTANT c\nVARIABLE x\n{definition}\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n"
    );
    std::fs::write(folder.join("Counter.tla"), module).unwrap();
    let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{directives}\n");
    std::fs::write(folder.join("Counter.cfg"), cfg).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(folder.join("Counter.tla"))
        .output()
        .expect("tla runs");
    let text = [output.stdout, output.stderr].concat();
    (
        output.status.code(),
        String::from_utf8_lossy(&text).into_owned(),
    )
}

#[test]
fn a_view_that_is_a_constant_is_an_error() {
    for (index, view) in [
        "V == <<1>>",
        "V == c",
        "W == 1\nV == LET y == W IN {y}",
        "V == RandomElement(1..3)",
        "V == LET y == TLCSet(3, 4) IN 5",
    ]
    .into_iter()
    .enumerate()
    {
        let (status, text) = check_module(
            &format!("constant_view_{index}"),
            view,
            "CONSTANT c = 3\nVIEW V",
        );
        assert_eq!(status, Some(151), "{view}: {text}");
        assert!(
            text.contains("the view function V cannot be a constant"),
            "{view}: {text}"
        );
    }
}

#[test]
fn a_view_that_reads_the_search_or_a_variable_is_kept() {
    for (index, (view, states)) in [
        ("V == TLCGet(\"level\")", 3),
        ("V == x - x", 1),
        ("V == 3", 1),
        ("V == TLCSet(1, 2)", 1),
    ]
    .into_iter()
    .enumerate()
    {
        let (status, text) = check_module(
            &format!("kept_view_{index}"),
            view,
            "CONSTANT c = 3\nVIEW V",
        );
        assert_eq!(status, Some(0), "{view}: {text}");
        let found = format!("{states} distinct states found");
        assert!(text.contains(&found), "{view}: {text}");
    }
}

#[test]
fn a_cfg_value_that_starts_with_a_digit_is_read_whole() {
    let (status, text) = check_module(
        "digit_value",
        "Inv == c # 1 /\\ ToString(c) = \"1a\"",
        "CONSTANT c = 1a\nINVARIANT Inv",
    );
    assert_eq!(status, Some(0), "{text}");
}
