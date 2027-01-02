//! Values and recursion too deep for the stack, intervals too large to list, and what a primed
//! `TLCGet("level")` and a printed Boolean are, as in TLC.

use std::process::Command;

const HOLDS: i32 = 0;
const INVARIANT_VIOLATED: i32 = 12;
const PROPERTY_VIOLATED: i32 = 13;
const EVALUATION_FAILS: i32 = 75;
const CONFIGURATION_REFUSED: i32 = 151;

const ENGINES: [&str; 2] = ["walker", "inference"];

/// Runs `body` on `engine` with `args` and gives the exit code and the output.
fn run(name: &str, engine: &str, body: &str, args: &[&str]) -> (Option<i32>, String) {
    run_with("", name, engine, body, args)
}

/// [`run`] with one more `directive` in the cfg.
fn run_with(
    directive: &str,
    name: &str,
    engine: &str,
    body: &str,
    args: &[&str],
) -> (Option<i32>, String) {
    let root = format!(
        "---- MODULE Root ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\nVARIABLE x\n\
         RECURSIVE Nest(_)\nNest(n) == IF n = 0 THEN 0 ELSE <<Nest(n - 1)>>\n{body}\n====\n"
    );
    run_root(directive, name, engine, &root, args)
}

/// [`run_with`] for the whole text of the module.
fn run_root(
    directive: &str,
    name: &str,
    engine: &str,
    root: &str,
    args: &[&str],
) -> (Option<i32>, String) {
    let dir = std::env::temp_dir().join(format!("tla_deep_values_{name}_{engine}"));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Root.tla"), root).unwrap();
    let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n{directive}\n");
    std::fs::write(dir.join("Root.cfg"), cfg).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("Root.tla")
        .args(args)
        .env("TLA_ENGINE", engine)
        .current_dir(&dir)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let text = String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned();
    (output.status.code(), text)
}

fn start_of(text: &str) -> String {
    text.chars().take(2_000).collect()
}

/// An error message, a trace and the JSON of either show a deeply nested value (#370). The frames
/// of a debug build are larger, and freeing a value takes the stack that they need (#873).
#[test]
fn a_deeply_nested_value_is_shown() {
    let depth = if cfg!(debug_assertions) {
        8_000
    } else {
        20_000
    };
    let in_error =
        format!("Init == x = 0\nNext == LET v == Nest({depth}) IN x' = v + 1\nInv == TRUE");
    let in_state = format!("Init == x = 0\nNext == x' = Nest({depth})\nInv == Len(<<x>>) = 2");
    let (in_error, in_state) = (in_error.as_str(), in_state.as_str());
    let runs: [(&str, &str, &[&str], i32); 5] = [
        ("error", in_error, &[], EVALUATION_FAILS),
        ("error_json", in_error, &["--json"], EVALUATION_FAILS),
        ("state", in_state, &["--continue"], INVARIANT_VIOLATED),
        (
            "state_json",
            in_state,
            &["--continue", "--json"],
            INVARIANT_VIOLATED,
        ),
        (
            "state_file",
            in_state,
            &["--continue", "--trace-json", "trace.json"],
            INVARIANT_VIOLATED,
        ),
    ];
    for (name, body, args, expected) in runs {
        for engine in ENGINES {
            let (code, text) = run(name, engine, body, args);
            let shown = start_of(&text);
            assert_eq!(code, Some(expected), "{name} {engine}: {shown}");
        }
    }
}

/// `n - 1` handed on 20,000 times is a number each time, not a sum of 20,000 terms (#480).
#[test]
fn a_deep_recursion_in_init_and_next_ends() {
    let body = "RECURSIVE Down(_), Step(_)\nDown(n) == IF n = 0 THEN x >= 0 ELSE Down(n - 1)\n\
                Step(n) == IF n = 0 THEN x' = (x + 1) % 3 ELSE Step(n - 1)\n\
                Init == x \\in 0..2 /\\ Down(20000)\nNext == Step(20000)\nInv == x \\in 0..2";
    let (code, text) = run("recursion", "walker", body, &[]);
    assert_eq!(code, Some(HOLDS), "{}", start_of(&text));
    assert!(text.contains("3 distinct states"), "{}", start_of(&text));
}

/// The same when the count starts from a variable or a constant, and when an argument uses its
/// parameter twice, which would double it at each level.
#[test]
fn a_recursion_on_a_state_or_a_constant_ends() {
    let from_state = "RECURSIVE Step(_)\nStep(n) == IF n = 0 THEN x' = 5000 ELSE Step(n - 1)\n\
                      Init == x = 5000\nNext == Step(x) /\\ x > 0\nInv == x = 5000";
    let from_constant = "Start == 5000\nRECURSIVE Down(_)\n\
                         Down(n) == IF n = 0 THEN x >= 0 ELSE Down(n - 1)\n\
                         Init == x = 1 /\\ Down(Start)\nNext == UNCHANGED x /\\ Down(Start)\n\
                         Inv == x = 1";
    let twice = "RECURSIVE Step(_, _)\n\
                 Step(n, k) == IF n = 0 THEN x' = (x + k) % 3\n\
                 \x20             ELSE Step(n - 1, IF n = 2 THEN k + 1 ELSE k)\n\
                 Init == x = 0\nNext == Step(60, 0)\nInv == x \\in 0..2";
    let largest = "RECURSIVE Step(_, _)\nf == [i \\in 0..40 |-> i]\n\
                   Step(n, m) == IF n = 0 THEN x' = m\n\
                   \x20             ELSE Step(n - 1, IF f[n] > m /\\ ~(n \\in {41}) THEN f[n] ELSE m)\n\
                   Init == x = 0\nNext == Step(40, 0)\nInv == x \\in {0, 40}";
    let interval = "RECURSIVE Down(_, _)\nDown(n, s) == IF n = 0 THEN 1 \\in s\n\
                    \x20             ELSE Down(n - 1, 0..(n * 1000000000))\n\
                    Init == x = 0 /\\ Down(3, {1})\nNext == UNCHANGED x\nInv == x = 0";
    for (name, body, states) in [
        ("largest", largest, "2 distinct states"),
        ("interval", interval, "1 distinct states"),
        ("from_state", from_state, "1 distinct states"),
        ("from_constant", from_constant, "1 distinct states"),
        ("twice", twice, "3 distinct states"),
    ] {
        let (code, text) = run(name, "walker", body, &[]);
        assert_eq!(code, Some(HOLDS), "{name}: {}", start_of(&text));
        assert!(text.contains(states), "{name}: {}", start_of(&text));
    }
}

/// The size of an interval is known without its elements, and one too large to list is an
/// error (#667).
#[test]
fn an_interval_too_large_to_list_is_an_error() {
    let least = "(0 - 9223372036854775807)";
    let behavior = "Init == x = 0\nNext == UNCHANGED x";
    for (name, invariant, expected, shown) in [
        (
            "size",
            "Cardinality(1..2000000000) = 2000000000 /\\ Cardinality(5..1) = 0".to_string(),
            HOLDS,
            "No errors found",
        ),
        (
            "size_too_large",
            format!("Cardinality({least}..9223372036854775807) > 0"),
            EVALUATION_FAILS,
            "is not a 64-bit integer",
        ),
        (
            "listed",
            format!("LET s == {least}..9223372036854775807 IN s # {{x}}"),
            EVALUATION_FAILS,
            "more than the 2147483647 that can be listed",
        ),
    ] {
        let body = format!("{behavior}\nInv == {invariant}");
        for engine in ENGINES {
            let (code, text) = run(name, engine, &body, &[]);
            assert_eq!(code, Some(expected), "{name} {engine}: {text}");
            assert!(text.contains(shown), "{name} {engine}: {text}");
        }
    }
}

/// Primed, `TLCGet("level")` is the level of the next state, also in a definition (#794).
#[test]
fn a_primed_level_is_that_of_the_next_state() {
    let forms = [
        ("definition", "D == TLCGet(\"level\")", "D'"),
        ("written", "", "(TLCGet(\"level\"))'"),
        ("operator", "D(k) == TLCGet(\"level\") + k", "D(0)'"),
        ("key", "D(k) == TLCGet(k)", "D(\"level\")'"),
        (
            "bound_key",
            "",
            "(CHOOSE n \\in {TLCGet(k) : k \\in {\"level\"}} : TRUE)'",
        ),
        (
            "key_and_written",
            "D(k) == TLCGet(k)",
            "(IF D(\"level\") = TLCGet(\"level\") THEN TLCGet(\"level\") ELSE 99)'",
        ),
        (
            "with_state",
            "D == TLCGet(\"level\") + 0 * x",
            "LET n == TLCGet(\"level\") IN n + 1",
        ),
    ];
    for (name, definition, next) in forms {
        let body = format!(
            "{definition}\nInit == x = 0\nNext == x < 5 /\\ x' = {next}\n\
             Inv == x # 1 /\\ (x # 0 => x = TLCGet(\"level\"))"
        );
        for engine in ENGINES {
            let (code, text) = run(&format!("level_{name}"), engine, &body, &[]);
            assert_eq!(code, Some(HOLDS), "{name} {engine}: {text}");
            assert!(
                text.contains("5 distinct states"),
                "{name} {engine}: {text}"
            );
        }
    }
}

/// A step changes the level, so `[A]_v` with the level in `v` has no stuttering step (#879).
#[test]
fn a_step_changes_the_level_in_a_subscript() {
    for (name, property, expected) in [
        ("only", "[][FALSE]_D", PROPERTY_VIOLATED),
        ("beside", "[][x' # x]_<<x, D>>", PROPERTY_VIOLATED),
        (
            "written",
            "[][x' # x]_<<x, TLCGet(\"level\")>>",
            PROPERTY_VIOLATED,
        ),
        ("holds", "[][D' = D + 1]_D", HOLDS),
        ("without", "[][x' # x]_x", HOLDS),
        (
            "failing",
            "[][TRUE]_(IF D > 3 THEN Head(<<>>) ELSE x)",
            HOLDS,
        ),
        ("infinite_unread", "[][TRUE]_{n \\in Nat : n < x}", HOLDS),
        ("infinite_point", "[][FALSE]_(F[1])", PROPERTY_VIOLATED),
        ("infinite", "[][FALSE]_F", PROPERTY_VIOLATED),
        ("infinite_same", "[][FALSE]_[n \\in Nat |-> n]", HOLDS),
        (
            "after_violation",
            "[][FALSE]_x /\\ [][FALSE]_(Head(<<>>))",
            PROPERTY_VIOLATED,
        ),
    ] {
        let body = format!(
            "D == TLCGet(\"level\")\nF == [n \\in Nat |-> n + D]\nInit == x = 1\n\
             Next == x' = IF x < 3 THEN x + 1 ELSE x\nInv == TRUE\nP == {property}"
        );
        for engine in ENGINES {
            let name = format!("subscript_{name}");
            let (code, text) = run_with("PROPERTY P", &name, engine, &body, &[]);
            assert_eq!(code, Some(expected), "{name} {engine}: {text}");
        }
    }
}

/// A constant that the cfg replaces by the level is the same on both sides of a step, in the
/// action and in the subscript.
#[test]
fn a_replaced_constant_is_the_same_in_a_subscript() {
    for (name, property, expected) in [
        ("alone", "[][FALSE]_c", HOLDS),
        ("defined", "[][FALSE]_E", HOLDS),
        ("primed", "[][c' = c /\\ E' = E]_<<x, c>>", HOLDS),
        ("beside", "[][D' = c]_<<x, c, D>>", PROPERTY_VIOLATED),
        ("differs", "[][D' = c + 1]_<<x, c, D>>", HOLDS),
        ("kept", "[][UNCHANGED <<c, E>>]_x", HOLDS),
        ("given", "[][FALSE]_(k(1))", HOLDS),
        ("walked", "[][FALSE]_(ENABLED (b /\\ x' = 1))", HOLDS),
        ("infinite", "[][FALSE]_<<f, f[1]>>", HOLDS),
        ("in_infinite", "[][FALSE]_[n \\in Nat |-> n + c]", HOLDS),
    ] {
        let body = format!(
            "CONSTANTS c, k(_), b, f\nFn == [n \\in Nat |-> n + TLCGet(\"level\")]\nPlus(n) == n + TLCGet(\"level\")\n\
             Early == PrintT(1) /\\ TLCGet(\"level\") < 2\nD == TLCGet(\"level\")\nLevel == TLCGet(\"level\")\nE == c + 0\nInit == x = 1\n\
             Next == x' = IF x < 3 THEN x + 1 ELSE x\nInv == TRUE\nP == {property}"
        );
        for engine in ENGINES {
            let name = format!("constant_{name}");
            let cfg = "CONSTANTS c <- Level k <- Plus b <- Early f <- Fn\nPROPERTY P";
            let (code, text) = run_with(cfg, &name, engine, &body, &[]);
            assert_eq!(code, Some(expected), "{name} {engine}: {text}");
        }
    }
}

/// `--check-refinement` does not take a step for a stuttering one if the level it gives a
/// variable changes.
#[test]
fn a_step_changes_the_level_in_a_refinement() {
    for (by, expected) in [(1, HOLDS), (2, PROPERTY_VIOLATED)] {
        let body = format!(
            "---- MODULE Counter ----\nEXTENDS Naturals\nVARIABLE y\nInit == y = 1\n\
             Next == y' = y + {by}\n====\nD == TLCGet(\"level\")\n\
             I == INSTANCE Counter WITH y <- D\nInit == x = 1\n\
             Next == x' = IF x < 3 THEN x + 1 ELSE x\nInv == TRUE"
        );
        let args = ["--check-refinement", "I"];
        let (code, text) = run(&format!("refinement_{by}"), "walker", &body, &args);
        assert_eq!(code, Some(expected), "{by}: {text}");
    }
}

/// After a step `Trace` has one state more and the same first state, in the subscript of `[A]_v`
/// as in the action (#887).
#[test]
fn a_step_adds_a_state_to_the_trace_in_a_subscript() {
    for (name, property, expected) in [
        ("length", "[][FALSE]_(Len(Trace))", PROPERTY_VIOLATED),
        ("beside", "[][x' # x]_<<x, Len(Trace)>>", PROPERTY_VIOLATED),
        ("whole", "[][Len(Trace') = Len(Trace) + 1]_Trace", HOLDS),
        ("first", "[][FALSE]_(Trace[1])", HOLDS),
        (
            "second",
            "[][FALSE]_(IF Len(Trace) > 1 THEN Trace[2].x ELSE 2)",
            HOLDS,
        ),
        ("last", "[][x' > x]_(Trace[Len(Trace)])", HOLDS),
        (
            "last_false",
            "[][FALSE]_(Trace[Len(Trace)])",
            PROPERTY_VIOLATED,
        ),
        ("level", "[][FALSE]_(Len(Trace) - TLCGet(\"level\"))", HOLDS),
        (
            "infinite",
            "[][FALSE]_[n \\in Nat |-> Len(Trace)]",
            PROPERTY_VIOLATED,
        ),
        (
            "infinite_in_tuple",
            "[][FALSE]_<<[n \\in Nat |-> Len(Trace)], 1>>",
            PROPERTY_VIOLATED,
        ),
        (
            "infinite_first",
            "[][FALSE]_[n \\in Nat |-> Trace[1].x]",
            HOLDS,
        ),
        (
            "infinite_point",
            "[][FALSE]_([n \\in Nat |-> n + Len(Trace)][1])",
            PROPERTY_VIOLATED,
        ),
    ] {
        let body = format!(
            "LOCAL INSTANCE TLCExt\nInit == x = 1\n\
             Next == x' = IF x < 3 THEN x + 1 ELSE x\nInv == TRUE\nP == {property}"
        );
        for engine in ENGINES {
            let name = format!("trace_subscript_{name}");
            let (code, text) = run_with("PROPERTY P", &name, engine, &body, &[]);
            assert_eq!(code, Some(expected), "{name} {engine}: {text}");
        }
    }
}

/// A constant that the cfg replaces by the `Trace` is the same on both sides of a step.
#[test]
fn a_constant_replaced_by_the_trace_is_the_same_in_a_subscript() {
    for (name, property, expected) in [
        ("alone", "[][FALSE]_c", HOLDS),
        ("primed", "[][c' = c]_x", HOLDS),
        ("differs", "[][FALSE]_(Len(Trace) - c)", PROPERTY_VIOLATED),
        ("whole", "[][Len(Trace) = c]_x", HOLDS),
    ] {
        let body = format!(
            "LOCAL INSTANCE TLCExt\nCONSTANT c\n\
             D == IF TLCGetOrDefault(9, FALSE) THEN Len(Trace) ELSE 0\n\
             Init == x = 1 /\\ TLCSet(9, TRUE)\nNext == x' = IF x < 3 THEN x + 1 ELSE x\n\
             Inv == TRUE\nP == {property}"
        );
        for engine in ENGINES {
            let name = format!("trace_constant_{name}");
            let cfg = "CONSTANT c <- D\nPROPERTY P";
            let (code, text) = run_with(cfg, &name, engine, &body, &[]);
            assert_eq!(code, Some(expected), "{name} {engine}: {text}");
        }
    }
}

/// Two functions over an infinite set that are made at the same state are equal, whether the
/// search reached the state or has it stored.
#[test]
fn functions_that_read_the_same_trace_are_equal() {
    let body = "LOCAL INSTANCE TLCExt\nF == [n \\in Nat |-> n + Len(Trace)]\nInit == x = 1\n\
                Next == Assert(TLCGet(x) = F, x) /\\ x' = IF x < 3 THEN x + 1 ELSE x\n\
                Inv == TLCSet(x, F)";
    for engine in ENGINES {
        let (code, text) = run("same_trace", engine, body, &[]);
        assert_eq!(code, Some(HOLDS), "{engine}: {text}");
    }
}

/// `--check-refinement` reads a `Trace` that the `WITH` gives a variable at the state after the
/// step too.
#[test]
fn a_step_adds_a_state_to_the_trace_in_a_refinement() {
    for (name, given, by, expected) in [
        ("length", "Len(Trace)", 1, HOLDS),
        ("length_by_two", "Len(Trace)", 2, PROPERTY_VIOLATED),
        ("first", "Trace[1].x", 1, HOLDS),
        ("infinite", "[n \\in Nat |-> Len(Trace)][0]", 1, HOLDS),
        ("infinite_first", "[n \\in Nat |-> Trace[1].x][0]", 1, HOLDS),
    ] {
        let body = format!(
            "LOCAL INSTANCE TLCExt\nI == INSTANCE Counter WITH y <- {given}\nInit == x = 1\n\
             Next == x' = IF x < 3 THEN x + 1 ELSE x\nInv == TRUE\n====\n\
             ---- MODULE Counter ----\nEXTENDS Naturals\nVARIABLE y\nInit == y = 1\n\
             Next == y' = y + {by}"
        );
        let args = ["--check-refinement", "I"];
        let (code, text) = run(&format!("trace_refined_{name}"), "walker", &body, &args);
        assert_eq!(code, Some(expected), "{name}: {text}");
    }
}

/// The state of a nested abstract module has a variable of the module around it only when it
/// occurs in the abstract `Init` or `Next` (#895).
#[test]
fn a_nested_abstract_module_has_the_variables_it_uses() {
    let own = "VARIABLE y\nInit == y = 1\n";
    for (name, module, with, expected) in [
        ("own", "Next == y' = 2", "1", HOLDS),
        ("given", "Next == y' = y + 1", "x \\div 3 + 1", HOLDS),
        ("other_next", "Next == y' = 2\nT_Next == x' = x", "1", HOLDS),
        ("aside", "Even == x % 2 = 0\nNext == y' = 2", "1", HOLDS),
        ("standard", "Next == y' = Len(<<y, y>>)", "1", HOLDS),
        ("changes", "Next == y' = 5", "x", PROPERTY_VIOLATED),
        (
            "kept",
            "Next == y' = 2 /\\ UNCHANGED x",
            "1",
            PROPERTY_VIOLATED,
        ),
        (
            "primed",
            "Next == y' = y /\\ x' = x + 2",
            "1",
            PROPERTY_VIOLATED,
        ),
        (
            "through",
            "Two == x + 2\nNext == y' = y /\\ x' = Two",
            "1",
            PROPERTY_VIOLATED,
        ),
        (
            "unchanged",
            "v == <<x, y>>\nw == <<v>>\nNext == y' = y /\\ UNCHANGED w",
            "1",
            PROPERTY_VIOLATED,
        ),
        (
            "around",
            "Next == y' = y /\\ f[1] = 7",
            "1",
            PROPERTY_VIOLATED,
        ),
        (
            "extended",
            "Next == y' = y /\\ Far = 7",
            "1",
            PROPERTY_VIOLATED,
        ),
        (
            "replaced",
            "Next == y' = y /\\ Given = 7",
            "1",
            PROPERTY_VIOLATED,
        ),
        (
            "replaced_later",
            "Next == y' = y /\\ Early = 7",
            "1",
            PROPERTY_VIOLATED,
        ),
        (
            "primed_function",
            "g[a \\in 0..2] == a + x\nNext == y' = y /\\ g'[1] = 99",
            "1",
            PROPERTY_VIOLATED,
        ),
    ] {
        let body = format!(
            "f[a \\in 0..3] == a + x\nGiven == 1\nEarly == 1\nMine == x + 5\n---- MODULE Shift ----\nEXTENDS Naturals\n\
             VARIABLE v\nFar == v + 5\n====\nLOCAL INSTANCE Shift WITH v <- x\n\
             ---- MODULE Counter ----\n{own}{module}\n====\nI == INSTANCE Counter WITH y <- {with}\n\
             Late == x + 5\nInit == x = 1\nNext == x' = IF x < 3 THEN x + 1 ELSE x\nInv == TRUE"
        );
        let args = ["--check-refinement", "I"];
        let name = format!("nested_{name}");
        let cfg = "CONSTANTS Given <- Mine Early <- Late";
        let (code, text) = run_with(cfg, &name, "walker", &body, &args);
        assert_eq!(code, Some(expected), "{name}: {text}");
    }
    for (given, expected) in [
        (" WITH c <- 1", HOLDS),
        (" WITH c <- x", PROPERTY_VIOLATED),
        (" WITH c <- TLCGet(\"level\")", PROPERTY_VIOLATED),
        ("", PROPERTY_VIOLATED),
    ] {
        let body = format!(
            "---- MODULE Counter ----\nCONSTANT c\nInit == c = 1\nNext == c = 7\n====\n\
             c == x\nI == INSTANCE Counter{given}\nInit == x = 1\n\
             Next == x' = IF x < 3 THEN x + 1 ELSE x\nInv == TRUE"
        );
        let args = ["--check-refinement", "I"];
        let (code, text) = run("nested_constant", "walker", &body, &args);
        assert_eq!(code, Some(expected), "{given}: {text}");
    }
    for (by, expected) in [(1, HOLDS), (2, PROPERTY_VIOLATED)] {
        let body = format!(
            "---- MODULE Counter ----\nInit == x = 1\nNext == x' = x + {by}\n====\n\
             I == INSTANCE Counter\nInit == x = 1\nNext == x' = IF x < 3 THEN x + 1 ELSE x\nInv == TRUE"
        );
        let args = ["--check-refinement", "I"];
        let (code, text) = run(&format!("nested_by_{by}"), "walker", &body, &args);
        assert_eq!(code, Some(expected), "{by}: {text}");
    }
}

/// A step that changes the value the instance gives a constant of the abstract module is no
/// stuttering one (#905).
#[test]
fn a_step_changes_a_constant_of_the_abstract_module() {
    let step = "Init == x = 1\nNext == x' = IF x < 3 THEN x + 1 ELSE x\nInv == TRUE";
    let one = "CONSTANT c\nInit == TRUE\nNext == c = 99";
    let operator = "CONSTANT F(_)\nInit == TRUE\nNext == F(1) = 99";
    for (name, module, before, after, expected) in [
        ("by_name", one, "c == x + 5", "", PROPERTY_VIOLATED),
        ("given", one, "", " WITH c <- x + 5", PROPERTY_VIOLATED),
        (
            "through",
            one,
            "D == x\nE == D + 5",
            " WITH c <- E",
            PROPERTY_VIOLATED,
        ),
        (
            "level",
            one,
            "",
            " WITH c <- TLCGet(\"level\")",
            PROPERTY_VIOLATED,
        ),
        (
            "enabled",
            one,
            "",
            " WITH c <- IF ENABLED (x < 3 /\\ x' = x) THEN 1 ELSE 2",
            PROPERTY_VIOLATED,
        ),
        ("same_value", one, "", " WITH c <- x \\div 5", HOLDS),
        ("fixed", one, "c == 5", "", HOLDS),
        ("random", one, "c == RandomElement(1..9)", "", HOLDS),
        ("primed", one, "", " WITH c <- x'", EVALUATION_FAILS),
        (
            "operator",
            operator,
            "G(a) == a + x",
            " WITH F <- G",
            EVALUATION_FAILS,
        ),
        (
            "fixed_operator",
            operator,
            "G(a) == a + 1",
            " WITH F <- G",
            HOLDS,
        ),
    ] {
        let body = format!(
            "{before}\nI == INSTANCE Shape{after}\n{step}\n====\n\
             ---- MODULE Shape ----\nEXTENDS Naturals\n{module}"
        );
        let args = ["--check-refinement", "I"];
        for engine in ENGINES {
            let (code, text) = run(&format!("constant_{name}"), engine, &body, &args);
            assert_eq!(code, Some(expected), "{name} {engine}: {text}");
        }
    }
}

/// A constant of an abstract module nested in the spec can stand for a variable that the spec
/// declares after it, and one that does not change makes no step a violation (#905).
#[test]
fn a_step_changes_a_constant_of_a_nested_abstract_module() {
    for (name, with, next, expected) in [
        (
            "later",
            "",
            "c < 3 /\\ x' = x /\\ c' = c + 1",
            PROPERTY_VIOLATED,
        ),
        ("kept", "", "x < 3 /\\ x' = x + 1 /\\ c' = c", HOLDS),
        (
            "same_value",
            " WITH c <- x \\div 5",
            "x < 3 /\\ x' = x + 1 /\\ c' = c + 1",
            HOLDS,
        ),
    ] {
        let body = format!(
            "---- MODULE Shape ----\nCONSTANT c\nInit == TRUE\nNext == c = 99\n====\nVARIABLE c\n\
             I == INSTANCE Shape{with}\nInit == x = 1 /\\ c = 1\nNext == {next}\nInv == TRUE"
        );
        check_refinement(&format!("nested_constant_{name}"), &body, expected);
    }
}

/// Checks that `--check-refinement I` ends with `expected` on `body` with each engine.
fn check_refinement(name: &str, body: &str, expected: i32) {
    for engine in ENGINES {
        let (code, text) = run(name, engine, body, &["--check-refinement", "I"]);
        assert_eq!(code, Some(expected), "{name} {engine}: {text}");
    }
}

/// [`check_refinement`] for a step that keeps `x` and changes `z`, with the constants of the
/// abstract `module` given by `with`.
fn check_beside(name: &str, module: &str, before: &str, with: &str, expected: i32) {
    let body = format!(
        "VARIABLE z\n{before}\nI == INSTANCE Shape WITH {with}\nInit == x = 1 /\\ z = 0\n\
         Next == x' = x /\\ z' = 1 - z\nInv == TRUE\n====\n\
         ---- MODULE Shape ----\nEXTENDS Naturals\n{module}"
    );
    check_refinement(name, &body, expected);
}

/// A step that changes nothing that the expression of a constant reads is a stuttering one,
/// also when the expression has no value.
#[test]
fn a_constant_without_a_value_does_not_change_in_a_stuttering_step() {
    for (name, given) in [
        ("domain", "<<7, 7>>[x + 4]"),
        ("choose", "CHOOSE n \\in 5..6 : n = x"),
    ] {
        let module = "CONSTANTS c, d\nInit == TRUE\nNext == c = 99 /\\ d = 1";
        let with = format!("c <- x, d <- {given}");
        check_beside(&format!("no_value_{name}"), module, "", &with, HOLDS);
    }
}

/// A constant that the abstract `Init` and `Next` do not use is no part of the abstract state.
#[test]
fn a_constant_that_the_abstract_module_does_not_use_does_not_count() {
    for (name, declared, next, with, expected) in [
        ("value", "c, u", "c = 99", "c <- x, u <- z", HOLDS),
        ("operator", "c, F(_)", "c = 99", "c <- x, F <- G", HOLDS),
        (
            "used",
            "c, u",
            "c = 99 /\\ Uses",
            "c <- x, u <- z",
            PROPERTY_VIOLATED,
        ),
    ] {
        let uses = if name == "used" {
            "Uses == u = 1\n"
        } else {
            ""
        };
        let module = format!("CONSTANTS {declared}\n{uses}Init == TRUE\nNext == {next}");
        let name = format!("unused_{name}");
        check_beside(&name, &module, "G(a) == a + z", with, expected);
    }
}

/// A constant that changes decides a step whichever constant is declared first, also when
/// another one has no value (#905).
#[test]
fn a_constant_that_changes_decides_a_step() {
    for (name, declared, with, expected) in [
        (
            "first",
            "c, d",
            "c <- z, d <- <<7>>[z + 1]",
            PROPERTY_VIOLATED,
        ),
        (
            "last",
            "d, c",
            "c <- z, d <- <<7>>[z + 1]",
            PROPERTY_VIOLATED,
        ),
        (
            "alone",
            "d, c",
            "c <- x, d <- <<7>>[z + 1]",
            EVALUATION_FAILS,
        ),
        ("operator", "F(_), c", "c <- z, F <- G", PROPERTY_VIOLATED),
    ] {
        let uses = if name == "operator" { "F(1)" } else { "d" };
        let module = format!("CONSTANTS {declared}\nInit == TRUE\nNext == c = 99 /\\ {uses} = 1");
        let name = format!("decides_{name}");
        check_beside(&name, &module, "G(a) == a + z", with, expected);
    }
}

/// An `ENABLED` has a value in one state, also when its action is the argument of an operator.
#[test]
fn a_constant_with_an_enabled_argument_has_a_value() {
    let module = "CONSTANT c\nInit == TRUE\nNext == c = 99";
    for (name, action, expected) in [
        ("same", "x < 9 /\\ x' = z", HOLDS),
        ("changes", "z = 0 /\\ x' = z", PROPERTY_VIOLATED),
    ] {
        let name = format!("enabled_argument_{name}");
        let with = format!("c <- IF En({action}) THEN 1 ELSE 2");
        check_beside(&name, module, "En(P) == ENABLED P", &with, expected);
    }
}

/// A constant that the cfg replaces by the level is the same on both sides of a step, as in a
/// subscript.
#[test]
fn a_constant_replaced_by_the_level_does_not_change_in_a_refinement() {
    let body = "CONSTANT c\nD == TLCGet(\"level\")\nI == INSTANCE Shape\nInit == x = 1\n\
                Next == x' = IF x < 3 THEN x + 1 ELSE x\nInv == TRUE\nP == [][I!Next]_c\n====\n\
                ---- MODULE Shape ----\nCONSTANT c\nInit == TRUE\nNext == c = 99";
    for engine in ENGINES {
        for (cfg, args) in [
            ("CONSTANT c <- D", &["--check-refinement", "I"][..]),
            ("CONSTANT c <- D\nPROPERTY P", &[]),
        ] {
            let (code, text) = run_with(cfg, "replaced_level", engine, body, args);
            assert_eq!(code, Some(HOLDS), "{engine}: {text}");
        }
    }
}

/// The abstract `Init` and `Next` can have a prefix that ends in `_`, and two of either are
/// refused (#906).
#[test]
fn an_abstract_module_has_one_init_and_next_with_a_prefix() {
    for (name, module, expected) in [
        ("one", "T_Init == y = 1\nT_Next == y' = y + 1", HOLDS),
        (
            "longer",
            "Ab_1_Init == y = 1\nAb_1_Next == y' = y + 1",
            HOLDS,
        ),
        (
            "violated",
            "T_Init == y = 1\nT_Next == y' = y + 2",
            PROPERTY_VIOLATED,
        ),
        (
            "exact",
            "T_Init == y = 7\nInit == y = 1\nT_Next == y' = 7\nNext == y' = y + 1",
            HOLDS,
        ),
        (
            "two_init",
            "T_Init == y = 1\nU_Init == y = 1\nT_Next == y' = y + 1",
            CONFIGURATION_REFUSED,
        ),
        (
            "with_parameter",
            "U_Init(a) == y = a\nT_Init == y = 1\nT_Next == y' = y + 1",
            HOLDS,
        ),
        (
            "two_next",
            "T_Init == y = 1\nT_Next == y' = y + 1\nTNext == y' = y + 1",
            CONFIGURATION_REFUSED,
        ),
    ] {
        let body = format!(
            "I == INSTANCE Counter WITH y <- x\nInit == x = 1\n\
             Next == x' = IF x < 3 THEN x + 1 ELSE x\nInv == TRUE\n====\n\
             ---- MODULE Counter ----\nEXTENDS Naturals\nVARIABLE y\n{module}"
        );
        let args = ["--check-refinement", "I"];
        let (code, text) = run(&format!("prefix_{name}"), "walker", &body, &args);
        assert_eq!(code, Some(expected), "{name}: {text}");
    }
}

/// A step whose values cannot be compared is an error, with `[A]_v` as with `--check-refinement`,
/// and a value that denotes the same at each level does not change.
#[test]
fn a_step_between_values_that_cannot_be_compared_is_an_error() {
    let step = "Init == x = 1\nNext == x' = IF x < 3 THEN x + 1 ELSE x\nInv == TRUE";
    for (name, given, expected) in [
        ("kinds", "IF x = 1 THEN 1 ELSE \"a\"", EVALUATION_FAILS),
        (
            "function",
            "[n \\in Nat |-> IF D > 0 THEN n ELSE 0]",
            EVALUATION_FAILS,
        ),
        ("filter", "{n \\in Nat : n < 5 /\\ D > 0}", EVALUATION_FAILS),
        ("constant", "[n \\in Nat |-> IF D > 0 THEN 1 ELSE 0]", HOLDS),
        ("changing", "[n \\in Nat |-> n + D]", PROPERTY_VIOLATED),
    ] {
        let body = format!(
            "D == TLCGet(\"level\")\nW == {given}\nI == INSTANCE Counter WITH y <- 1, s <- W\n\
             {step}\nP == [][FALSE]_W\n====\n---- MODULE Counter ----\nEXTENDS Naturals\n\
             VARIABLES y, s\nInit == y = 1 /\\ s = s\nNext == y' = y + 1 /\\ s' = s"
        );
        let args = ["--check-refinement", "I"];
        let (code, text) = run(&format!("compared_{name}"), "walker", &body, &args);
        assert_eq!(code, Some(expected), "{name}: {text}");
        for engine in ENGINES {
            let name = format!("compared_{name}_property");
            let (code, text) = run_with("PROPERTY P", &name, engine, &body, &[]);
            assert_eq!(code, Some(expected), "{name} {engine}: {text}");
        }
    }
}

/// A variable that changes makes a step no stuttering one, also when the values of another one
/// cannot be compared, whichever is declared first.
#[test]
fn a_variable_that_changes_decides_a_step() {
    for variables in ["a, b", "b, a"] {
        for given in [
            "IF x = 1 THEN 1 ELSE \"a\"",
            "[n \\in Nat |-> IF x > 0 THEN n ELSE 0]",
        ] {
            let body = format!(
                "I == INSTANCE Counter WITH a <- {given}, b <- x\nInit == x = 1\n\
                 Next == x' = IF x < 3 THEN x + 1 ELSE x\nInv == TRUE\n====\n\
                 ---- MODULE Counter ----\nVARIABLES {variables}\nInit == TRUE\nNext == FALSE"
            );
            let args = ["--check-refinement", "I"];
            let (code, text) = run("decided", "walker", &body, &args);
            assert_eq!(code, Some(PROPERTY_VIOLATED), "{variables} {given}: {text}");
        }
    }
}

/// A Boolean is written `TRUE` or `FALSE` (#633).
#[test]
fn a_boolean_is_printed_as_tla_writes_it() {
    let body = "Init == x = TRUE /\\ PrintT(<<TRUE, FALSE, {TRUE}, [a |-> FALSE]>>)\n\
                Next == UNCHANGED x\n\
                Inv == ToString(<<x, FALSE>>) = \"<<TRUE, FALSE>>\"";
    for engine in ENGINES {
        let (code, text) = run("boolean", engine, body, &[]);
        assert_eq!(code, Some(HOLDS), "{engine}: {text}");
        let printed = "<<TRUE, FALSE, {TRUE}, [a |-> FALSE]>>";
        assert!(text.contains(printed), "{engine}: {text}");
    }
}

/// A primed set filter reads a definition of a named instance that has no state (#739).
#[test]
fn a_primed_filter_reads_a_constant_definition_of_an_instance() {
    let body = "---- MODULE Part ----\nEXTENDS Integers\nCONSTANT C\nS == {s \\in C : s > 0}\n====\n\
                I == INSTANCE Part WITH C <- {1, 3}\nInit == x = 0\n\
                Next == x < 2 /\\ x' = x + 1 /\\ (1 \\in {v \\in Nat : v \\in I!S})'\n\
                Inv == x \\in 0..2";
    for engine in ENGINES {
        let (code, text) = run("filter", engine, body, &[]);
        assert_eq!(code, Some(HOLDS), "{engine}: {text}");
        assert!(text.contains("3 distinct states"), "{engine}: {text}");
    }
}

/// The names that the abstract `Init` and `Next` use are found through the instances of the abstract
/// module, and a name of the language or of a standard module is not one that could be a constant.
#[test]
fn the_constants_that_an_abstract_module_uses_are_found_through_its_instances() {
    let leaf = "---- MODULE Leaf ----\nEXTENDS Naturals\nCONSTANT d\nNever == d = 99\n\
                Ignores(a) == a = 98\nParts == /\\ d = 99\n         /\\ d = 98\n====\n\
                ---- MODULE Between ----\nCONSTANT c\nL == INSTANCE Leaf WITH d <- c";
    for (name, before, next, uses_c) in [
        ("boolean", "", "c = 99 /\\ TRUE \\in BOOLEAN", true),
        ("string", "", "c = 99 /\\ \"a\" \\in STRING", true),
        (
            "instance",
            "J == INSTANCE Leaf WITH d <- c",
            "J!Never",
            true,
        ),
        (
            "same_name",
            "d == c + 1\nJ == INSTANCE Leaf",
            "J!Never",
            true,
        ),
        ("parameter", "J(d) == INSTANCE Leaf", "J(c)!Never", true),
        (
            "let",
            "Of(p) == LET v == p + 1\n             J == INSTANCE Leaf WITH d <- v\n         IN J!Never",
            "Of(c)",
            true,
        ),
        ("path", "J == INSTANCE Between", "J!L!Never", true),
        ("unnamed", "INSTANCE Between", "L!Never", true),
        (
            "local",
            "LOCAL D == c\nLOCAL J == INSTANCE Leaf WITH d <- D",
            "J!Never",
            true,
        ),
        (
            "in_with",
            "K == INSTANCE Leaf WITH d <- c\nJ == INSTANCE Leaf WITH d <- IF K!Never THEN 1 ELSE c",
            "J!Never",
            true,
        ),
        ("part", "J == INSTANCE Leaf WITH d <- c", "J!Parts!1", true),
        (
            "not_used",
            "J == INSTANCE Leaf WITH d <- c",
            "J!Ignores(1)",
            false,
        ),
    ] {
        let module =
            format!("CONSTANTS c, u\n{before}\nInit == TRUE\nNext == {next}\n====\n{leaf}");
        let changed = if uses_c { PROPERTY_VIOLATED } else { HOLDS };
        for (given, with, expected) in [
            ("kept", "c <- x, u <- z", HOLDS),
            ("changed", "c <- z, u <- x", changed),
        ] {
            let name = format!("through_{name}_{given}");
            check_beside(&name, &module, "", with, expected);
        }
    }
}

/// So are the variables that a nested abstract module sees around it, also through an instance that
/// the module around it declares.
#[test]
fn the_variables_that_a_nested_abstract_module_uses_are_found_through_instances() {
    let around = "J == INSTANCE Leaf WITH d <- z";
    for (name, before, own, next, expected) in [
        ("boolean", "", "", "y = 99 /\\ TRUE \\in BOOLEAN", HOLDS),
        (
            "own",
            "",
            "J == INSTANCE Leaf WITH d <- y",
            "J!Never",
            HOLDS,
        ),
        (
            "parameter",
            "",
            "J(p) == INSTANCE Leaf WITH d <- p",
            "J(y)!Never",
            HOLDS,
        ),
        ("around", around, "", "J!Never", PROPERTY_VIOLATED),
        ("around_not_used", around, "", "J!Ignores(1)", HOLDS),
    ] {
        let body = format!(
            "VARIABLE z\n{before}\n---- MODULE Inner ----\nVARIABLE y\n{own}\nInit == TRUE\n\
             Next == {next}\n====\nI == INSTANCE Inner WITH y <- x\nInit == x = 1 /\\ z = 0\n\
             Next == x' = x /\\ z' = 1 - z\nInv == TRUE\n====\n\
             ---- MODULE Leaf ----\nEXTENDS Naturals\nCONSTANT d\nNever == d = 99\nIgnores(a) == a = 98"
        );
        check_refinement(&format!("nested_through_{name}"), &body, expected);
    }
}

/// A nested abstract module uses the variables that a definition reads which the cfg puts in place
/// of one that it uses, and no others.
#[test]
fn a_nested_abstract_module_uses_what_a_replacement_reads() {
    for (name, next, expected) in [
        ("constant", "Early = 99", HOLDS),
        ("operator", "Of(1) = 99", HOLDS),
        ("read", "Beside = 99", PROPERTY_VIOLATED),
    ] {
        let body = format!(
            "VARIABLE z\nEarly == 1\nBeside == 1\nOf(a) == a\n---- MODULE Inner ----\n\
             Init == TRUE\nNext == {next}\n====\nI == INSTANCE Inner\nLate == x + 5\n\
             LateBeside == z + 5\nLateOf(a) == a + x\nInit == x = 1 /\\ z = 0\n\
             Next == x' = x /\\ z' = 1 - z\nInv == TRUE"
        );
        let cfg = "CONSTANTS Early <- Late Beside <- LateBeside Of <- LateOf";
        let name = format!("replaced_later_{name}");
        for engine in ENGINES {
            let args = ["--check-refinement", "I"];
            let (code, text) = run_with(cfg, &name, engine, &body, &args);
            assert_eq!(code, Some(expected), "{name} {engine}: {text}");
        }
    }
}

/// A definition of the spec that the cfg puts in place of one that the abstract module uses can
/// change in a step, which is then not a stuttering one (#923).
#[test]
fn a_step_changes_what_replaces_a_definition_of_the_abstract_module() {
    for (name, late, module, cfg, expected) in [
        (
            "shared",
            "Late == z + 5",
            "INSTANCE Shared\nNext == Op = 99",
            "Op <- Late",
            PROPERTY_VIOLATED,
        ),
        (
            "own",
            "Late == z + 5",
            "Own == 1\nNext == Own = 99",
            "Own <- [Shape] Late",
            PROPERTY_VIOLATED,
        ),
        (
            "through_an_instance",
            "Late == z + 5",
            "J == INSTANCE Shared\nNext == J!Twice = 99",
            "Op <- [Shared] Late",
            PROPERTY_VIOLATED,
        ),
        (
            "kept",
            "Late == x + 5",
            "INSTANCE Shared\nNext == Op = 99",
            "Op <- Late",
            HOLDS,
        ),
        (
            "same_value",
            "Late == z \\div 2",
            "INSTANCE Shared\nNext == Op = 99",
            "Op <- Late",
            HOLDS,
        ),
        (
            "not_used",
            "Late == z + 5",
            "INSTANCE Shared\nNext == FALSE",
            "Op <- Late",
            HOLDS,
        ),
        (
            "parameter_kept",
            "LateOf(a) == a + x",
            "INSTANCE Shared\nNext == Of(1) = 99",
            "Of <- LateOf",
            HOLDS,
        ),
        (
            "with_a_prime_it_does_not_use",
            "Late == LET next == z' IN z + 5",
            "INSTANCE Shared\nNext == Op = 99",
            "Op <- Late",
            PROPERTY_VIOLATED,
        ),
        (
            "used_by_an_action",
            "Late == z + 5\nLateOf(a) == Op = 99 /\\ x' = a",
            "INSTANCE Shared\nNext == Of(1)",
            "Op <- Late Of <- LateOf",
            PROPERTY_VIOLATED,
        ),
        (
            "action",
            "Late == x < 2 /\\ x' = x + 1 /\\ z' = 0",
            "INSTANCE Shared\nNext == Op",
            "Op <- Late",
            HOLDS,
        ),
        (
            "action_with_a_parameter",
            "LateOf(a) == x' = x + a /\\ z = 0",
            "INSTANCE Shared\nNext == Of(1)",
            "Of <- LateOf",
            HOLDS,
        ),
        (
            "the_next_itself",
            "Late == z = 0",
            "INSTANCE Shared\nNext == x' = x + 1",
            "Next <- [Shape] Late",
            HOLDS,
        ),
        (
            "action_through_a_value",
            "Inner == z\nLate == Twice * 0\nLateOf(a) == Op = 99 /\\ x' = a",
            "INSTANCE Shared\nNext == Of(1)",
            "Op <- Late Twice <- Inner Of <- LateOf",
            HOLDS,
        ),
        (
            "action_of_an_operator_parameter",
            "Late == LET Do(F(_), n) == F(n) Step(n) == x' = n + 1 /\\ z = 0 IN Do(Step, 1)",
            "INSTANCE Shared\nNext == Op",
            "Op <- Late",
            HOLDS,
        ),
        (
            "action_of_a_recursion",
            "RECURSIVE Do(_, _)\n\
             Do(n, a) == IF n = 0 THEN a ELSE Do(n - 1, a /\\ x' = n + z)\nLate == Do(2, TRUE)",
            "INSTANCE Shared\nNext == Op",
            "Op <- Late",
            HOLDS,
        ),
        (
            "action_of_an_instance",
            "J == INSTANCE Steps\nLate == J!Step",
            "INSTANCE Shared\nNext == Op",
            "Op <- Late",
            HOLDS,
        ),
        (
            "disabled_action_of_an_instance",
            "J == INSTANCE Steps\nLate == z + 5\nLateOf(a) == J!Off(Op) /\\ x = a",
            "INSTANCE Shared\nNext == Of(7)",
            "Op <- Late Of <- LateOf",
            PROPERTY_VIOLATED,
        ),
        (
            "disabled_action_without_parameters",
            "J == INSTANCE Steps\nLate == J!Off(Twice)\nInner == z",
            "INSTANCE Shared\nNext == Op",
            "Op <- Late Twice <- Inner",
            PROPERTY_VIOLATED,
        ),
        (
            "action_of_an_instance_or_a_value",
            "J == INSTANCE Steps\nLate == z = 1 \\/ J!Off(1)",
            "VARIABLE x\nINSTANCE Shared\nNext == Op /\\ x = 9",
            "Op <- Late",
            HOLDS,
        ),
        (
            "action_of_a_given_instance",
            "J(c) == INSTANCE Given\nLate == z = 1 \\/ J(1)!Via",
            "VARIABLE x\nINSTANCE Shared\nNext == Op /\\ x = 9",
            "Op <- Late",
            HOLDS,
        ),
        (
            "value_of_an_instance",
            "J == INSTANCE Steps\nLate == LET next == z' IN J!Next",
            "INSTANCE Shared\nNext == Op = 99",
            "Op <- Late",
            PROPERTY_VIOLATED,
        ),
        (
            "used_by_init_only",
            "Late == z + 5",
            "INSTANCE Shared\nInit == Op = 5\nNext == FALSE",
            "Op <- Late",
            HOLDS,
        ),
    ] {
        let body = replaced_in_shape(late, module);
        for engine in ENGINES {
            let name = format!("replaced_{name}");
            let args = ["--check-refinement", "I"];
            let (code, text) = run_with(&format!("CONSTANT {cfg}"), &name, engine, &body, &args);
            assert_eq!(code, Some(expected), "{name} {engine}: {text}");
        }
    }
}

/// Whether the values of an operator change cannot be told, which is an error.
#[test]
fn a_replacement_with_parameters_that_may_change_is_an_error() {
    let body = replaced_in_shape("LateOf(a) == a + z", "INSTANCE Shared\nNext == Of(1) = 99");
    for engine in ENGINES {
        let args = ["--check-refinement", "I"];
        let cfg = "CONSTANT Of <- LateOf";
        let (code, text) = run_with(cfg, "replaced_operator", engine, &body, &args);
        assert!(
            !matches!(code, Some(HOLDS | PROPERTY_VIOLATED)),
            "{engine}: {text}"
        );
        let message = "changes `LateOf`, which the cfg puts in place of a definition";
        assert!(text.contains(message), "{engine}: {text}");
    }
}

/// A spec that keeps `x` and changes `z`, with the definition `late` and an instance `I` of the
/// abstract `module`, which has `Op`, `Of` and `Twice` of a module that the spec has too.
/// `Init` is TRUE if `module` has none.
fn replaced_in_shape(late: &str, module: &str) -> String {
    let init = match module.contains("Init ==") {
        true => "",
        false => "Init == TRUE\n",
    };
    format!(
        "VARIABLE z\nINSTANCE Shared\n{late}\nI == INSTANCE Shape\nInit == x = 1 /\\ z = 0\n\
         Next == x' = x /\\ z' = 1 - z\nInv == TRUE\n====\n\
         ---- MODULE Shape ----\nEXTENDS Naturals\n{module}\n{init}====\n\
         ---- MODULE Shared ----\nEXTENDS Naturals\nOp == 1\nOf(a) == a\nTwice == 2 * Op\n====\n\
         ---- MODULE Steps ----\nEXTENDS Naturals\nVARIABLES x, z\n\
         Step == x' = x + 1 /\\ z = 0\nNext == z + 5\n\
         Off(a) == x = 7 /\\ x' = a\n====\n\
         ---- MODULE Given ----\nEXTENDS Naturals\nCONSTANT c\nVARIABLE x\n\
         Off == x = 7 /\\ x' = c\nVia == Off"
    )
}

/// A definition around a nested abstract module is no constant of it: the variables that the
/// definition reads count, however the module around has it and whatever kind it is.
#[test]
fn a_nested_abstract_module_uses_what_a_definition_around_it_reads() {
    let leaf = "---- MODULE Leaf ----\nEXTENDS Naturals\nCONSTANT d\nPlus(a) == a + d";
    for (kind, definition, next) in [
        ("boolean", "Op == {v} = 99", "Op"),
        ("same_value", "Op == {v} \\div 9", "Op = 99"),
        (
            "parameter",
            "By(a) == a + {v}\nOp(a) == By(a)",
            "Op(1) = 99",
        ),
        ("infix", "a ++ b == a + b + {v}", "1 ++ 2 = 99"),
        (
            "recursive",
            "RECURSIVE Op(_)\nOp(n) == IF n = 0 THEN {v} ELSE Op(n - 1)",
            "Op(2) = 99",
        ),
        (
            "takes_operator",
            "Op(F(_), a) == F(a) + {v}\nSame(a) == a",
            "Op(Same, 1) = 99",
        ),
        ("operator_argument", "Op(a) == a + {v}", "Ap(Op, 1) = 99"),
        ("action", "Op == {v}' = {v} + 7", "Op"),
        (
            "instance",
            "J == INSTANCE Leaf WITH d <- {v}",
            "J!Plus(1) = 99",
        ),
        (
            "local_instance",
            "LOCAL K == INSTANCE Leaf WITH d <- {v}\nOp == K!Plus(1)",
            "Op = 99",
        ),
    ] {
        let over = |variable: &str| definition.replace("{v}", variable);
        let inner = format!(
            "---- MODULE Inner ----\nAp(F(_), a) == F(a)\nInit == TRUE\nNext == {next}\n====\n\
             I == INSTANCE Inner"
        );
        let written = format!("VARIABLE z\n{}", over("z"));
        let instanced = format!("VARIABLE y\n{}", over("y"));
        let instance = "INSTANCE Outer WITH y <- z";
        for (place, extends, around, module) in [
            ("written", "", format!("{written}\n{inner}"), String::new()),
            ("extended", ", Outer", inner.clone(), written.clone()),
            (
                "there",
                ", Outer",
                String::new(),
                format!("{written}\n{inner}"),
            ),
            (
                "unnamed",
                "",
                format!("VARIABLE z\n{instance}\n{inner}"),
                instanced.clone(),
            ),
            (
                "local",
                "",
                format!("VARIABLE z\nLOCAL {instance}\n{inner}"),
                instanced,
            ),
        ] {
            for (step, expected) in [
                ("x' = x /\\ z' = 1 - z", PROPERTY_VIOLATED),
                ("x' = 1 - x /\\ z' = z", HOLDS),
            ] {
                let name = format!("around_{place}_{kind}_{expected}");
                let root = format!(
                    "---- MODULE Root ----\nEXTENDS Naturals{extends}\nVARIABLE x\n{around}\n\
                     Init == x = 1 /\\ z = 0\nNext == {step}\nInv == TRUE\n====\n\
                     ---- MODULE Outer ----\nEXTENDS Naturals\n{module}\n====\n{leaf}\n====\n"
                );
                for engine in ENGINES {
                    let args = ["--check-refinement", "I"];
                    let (code, text) = run_root("", &name, engine, &root, &args);
                    assert_eq!(code, Some(expected), "{name} {engine}: {text}");
                }
            }
        }
    }
}

/// The message about a constant that is an infix operator names it as the module writes it.
#[test]
fn an_infix_constant_that_reads_the_state_cannot_be_compared() {
    let body = "VARIABLE z\nG(a, b) == a + b + z\nI == INSTANCE Shape WITH ++ <- G\n\
                Init == x = 1 /\\ z = 0\nNext == x' = x /\\ z' = 1 - z\nInv == TRUE\n====\n\
                ---- MODULE Shape ----\nEXTENDS Naturals\nCONSTANT _++_\nInit == TRUE\n\
                Next == 1 ++ 2 = 99";
    for engine in ENGINES {
        let args = ["--check-refinement", "I"];
        let (code, text) = run("infix_constant", engine, body, &args);
        assert_eq!(code, Some(EVALUATION_FAILS), "{engine}: {text}");
        assert!(
            text.contains("changes the constant `++` of the abstract module"),
            "{engine}: {text}"
        );
    }
}
