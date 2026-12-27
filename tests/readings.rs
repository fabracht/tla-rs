//! Expressions that were read or evaluated as another one: the verdict of each spec is
//! TLC's, unless its test says otherwise.

use std::process::Command;

struct Case<'a> {
    name: &'a str,
    initial: &'a str,
    definitions: &'a str,
    directive: &'a str,
    exit_code: i32,
}

fn invariant<'a>(name: &'a str, definitions: &'a str, exit_code: i32) -> Case<'a> {
    Case {
        name,
        initial: "0",
        definitions,
        directive: "INVARIANT Inv",
        exit_code,
    }
}

fn property<'a>(name: &'a str, initial: &'a str, definitions: &'a str, exit_code: i32) -> Case<'a> {
    Case {
        name,
        initial,
        definitions,
        directive: "PROPERTY Inv",
        exit_code,
    }
}

const HOLDS: i32 = 0;
const VIOLATED: i32 = 12;
const PROPERTY_VIOLATED: i32 = 13;
const EVALUATION_ERROR: i32 = 75;
const NO_PARSE: i32 = 150;

const UPDATES: &str = "---- MODULE Updates ----
CONSTANT c
Upd(f, i, G(_)) == [f EXCEPT ![i] = G(@)]
Both == [<<70>> EXCEPT ![1] = LET k == @ IN <<k, c>>][1]
Given == c
Always(e) == []e
Same(e) == UNCHANGED e
====
";

fn assert_exit_codes(cases: &[Case]) {
    for case in cases {
        let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("reading_{}", case.name));
        std::fs::create_dir_all(&dir).unwrap();
        let module = format!(
            "---- MODULE Reading ----\nEXTENDS Integers, Sequences\nVARIABLE x\n\
             Init == x = {}\nNext == UNCHANGED x\n{}\n====\n",
            case.initial, case.definitions
        );
        std::fs::write(dir.join("Reading.tla"), module).unwrap();
        std::fs::write(dir.join("Updates.tla"), UPDATES).unwrap();
        let cfg = format!("INIT Init\nNEXT Next\n{}\n", case.directive);
        std::fs::write(dir.join("Reading.cfg"), cfg).unwrap();
        for engine in ["walker", "inference"] {
            let output = Command::new(env!("CARGO_BIN_EXE_tla"))
                .arg("Reading.tla")
                .env("TLA_ENGINE", engine)
                .current_dir(&dir)
                .output()
                .unwrap();
            assert_eq!(
                output.status.code(),
                Some(case.exit_code),
                "{} {engine}: {}{}",
                case.name,
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}

/// `[f EXCEPT ![k] = e]` is `f` when `k` is outside its domain, and `e` is not evaluated
/// (*Specifying Systems*, page 302) (#692).
#[test]
fn an_update_outside_the_domain_changes_nothing() {
    assert_exit_codes(&[
        invariant(
            "except_sequence",
            "Inv == [<<1, 2>> EXCEPT ![5] = 7, ![-1] = 8, ![1] = @ + 1] = <<2, 2>>",
            HOLDS,
        ),
        invariant(
            "except_function",
            "f == [n \\in 2..4 |-> n]\nInv == [f EXCEPT ![1] = 7] = f",
            HOLDS,
        ),
        invariant(
            "except_record",
            "r == [a |-> 1]\nInv == [r EXCEPT !.b = 7, !.a = 2] = [a |-> 2]",
            HOLDS,
        ),
        invariant(
            "except_nested",
            "r == [a |-> <<1>>]\nInv == [r EXCEPT !.a[2] = @, !.b[1] = 1 \\div 0] = r",
            HOLDS,
        ),
        invariant(
            "except_infinite",
            "f == [n \\in Nat |-> n]\nInv == [f EXCEPT ![-1] = 7][3] = 3",
            HOLDS,
        ),
        invariant(
            "except_kind",
            "Inv == [<<1, 2>> EXCEPT ![\"a\"] = 7] = <<1, 2>>",
            EVALUATION_ERROR,
        ),
        invariant(
            "except_empty_domain",
            "f == [n \\in {} |-> n]\nInv == [f EXCEPT ![\"a\"] = 7, ![1] = 8, ![{1}] = 9] = f",
            HOLDS,
        ),
        Case {
            name: "except_model_value",
            initial: "0",
            definitions: "CONSTANT m\nf == [n \\in {1, 2} |-> n]\nr == [k \\in {\"a\"} |-> 1]\n\
                          Inv == [f EXCEPT ![m] = 7] = f /\\ [r EXCEPT ![m] = 7] = r",
            directive: "CONSTANT m = m\nINVARIANT Inv",
            exit_code: HOLDS,
        },
    ]);
}

/// `@` is the old value of the update it is written in, also in a definition or a `LAMBDA`
/// that the new value of another update uses (#682). TLC reads the `@` of that other update
/// for an operator with parameters and for a `LAMBDA`.
#[test]
fn an_old_value_belongs_to_the_update_it_is_written_in() {
    assert_exit_codes(&[
        invariant(
            "at_function",
            "Inv == [<<5>> EXCEPT ![1] =\n  LET h[e \\in 1..2] == @ + e IN [<<70>> EXCEPT ![1] = h[1]][1]] = <<6>>",
            HOLDS,
        ),
        invariant(
            "at_operator",
            "Inv == [<<5>> EXCEPT ![1] =\n  LET h(e) == @ + e IN [<<70>> EXCEPT ![1] = h(1) + @][1]] = <<76>>",
            HOLDS,
        ),
        invariant(
            "at_infix",
            "Inv == [<<5>> EXCEPT ![1] =\n  LET a ++ b == a + b + @ IN [<<70>> EXCEPT ![1] = 1 ++ 2][1]] = <<8>>",
            HOLDS,
        ),
        invariant(
            "at_lambda",
            "Op(O(_)) == [<<70>> EXCEPT ![1] = O(1)][1]\n\
             Inv == [<<5>> EXCEPT ![1] = Op(LAMBDA e : @ + e)] = <<6>>",
            HOLDS,
        ),
        invariant(
            "at_inner",
            "Inv == [<<5>> EXCEPT ![1] =\n  LET h(e) == [<<70>> EXCEPT ![1] = @ + e][1] IN h(@)] = <<75>>",
            HOLDS,
        ),
        invariant(
            "at_argument",
            "Upd(f, i, G(_)) == [f EXCEPT ![i] = G(@)]\n\
             Inv == Upd(<<1, 2>>, 1, LAMBDA r : Upd(<<r, 10>>, 2, LAMBDA q : q + r)[2]) = <<11, 2>>",
            HOLDS,
        ),
        invariant(
            "at_instance",
            "M == INSTANCE Updates WITH c <- 0\n\
             Inv == M!Upd(<<1, 2>>, 1, LAMBDA r : M!Upd(<<r, 10>>, 2, LAMBDA q : q + r)[2]) = <<11, 2>>",
            HOLDS,
        ),
        invariant(
            "at_with",
            "Inv == [<<5>> EXCEPT ![1] = LET M == INSTANCE Updates WITH c <- @ IN M!Both] = <<<<70, 5>>>>",
            HOLDS,
        ),
        invariant(
            "at_with_function",
            "Inv == [<<5>> EXCEPT ![1] =\n  LET h[e \\in 0..1] == @ + e\n      M == INSTANCE Updates WITH c <- h[1]\n  IN M!Both] = <<<<70, 6>>>>",
            HOLDS,
        ),
    ]);
}

/// An operator that primes its parameter takes the expression and not its value, and `@` in
/// it is still the old value of the update it is written in (#765), which has no next state.
#[test]
fn an_old_value_passed_to_an_operator_that_primes_it_is_kept() {
    assert_exit_codes(&[
        invariant(
            "primed_old_value",
            "Up(a) == [<<70>> EXCEPT ![1] = a'][1]\nTwice(a) == Up(a)\n\
             Inv == ENABLED (x' = x + 1 /\\ [<<5>> EXCEPT ![1] = Twice(@)] = <<5>>)",
            HOLDS,
        ),
        invariant(
            "primed_old_value_among_others",
            "Up(a) == [<<70>> EXCEPT ![1] = a'][1]\n\
             Inv == ENABLED (x' = x + 1 /\\ [<<5>> EXCEPT ![1] = Up(@ + x) + Up(@)] = <<11>>)",
            HOLDS,
        ),
        invariant(
            "unchanged_old_value",
            "Up(a) == [<<70>> EXCEPT ![1] = UNCHANGED a][1]\n\
             Inv == ENABLED (x' = x + 1 /\\\n\
             \x20 <<[<<5>> EXCEPT ![1] = Up(@)], [<<6>> EXCEPT ![1] = Up(@ + x)]>> = <<<<TRUE>>, <<FALSE>>>>)",
            HOLDS,
        ),
        invariant(
            "unchanged_old_value_in_an_instance",
            "M == INSTANCE Updates WITH c <- 0\nP(c) == INSTANCE Updates\n\
             Inv == ENABLED (x' = x + 1 /\\\n\
             \x20 <<[<<5>> EXCEPT ![1] = M!Same(@)], [<<6>> EXCEPT ![1] = P(1)!Same(<<@, x>>)]>> = <<<<TRUE>>, <<FALSE>>>>)",
            HOLDS,
        ),
    ]);
}

/// A function that a `LET` of such an operator defines is evaluated where it is applied, also
/// in the new value of another update, and an `@` in it is not the old value of that one.
#[test]
fn an_old_value_in_a_let_function_of_an_operator_is_kept() {
    let forms = [
        (
            "value",
            "LET h == [i \\in 0..2 |-> a' + i] IN [<<70>> EXCEPT ![1] = h[1]][1]",
        ),
        (
            "definition",
            "LET h[i \\in 0..2] == a' + i IN [<<70>> EXCEPT ![1] = h[1]][1]",
        ),
        (
            "recursive",
            "LET h[i \\in 0..2] == IF i = 0 THEN a' ELSE h[i - 1] + 1 IN [<<70>> EXCEPT ![1] = h[1]][1]",
        ),
        (
            "operator",
            "LET h == Counts(a) IN [<<70>> EXCEPT ![1] = h[1]][1]",
        ),
        (
            "two_updates",
            "LET h == [i \\in 0..2 |-> a' + i] IN [<<70, 80>> EXCEPT ![2] = 9, ![1] = h[0] + @ - 69][1]",
        ),
        (
            "two_functions",
            "LET k == [i \\in 0..2 |-> a' + i] h == [i \\in 0..2 |-> k[i]] IN [<<70>> EXCEPT ![1] = h[1]][1]",
        ),
    ];
    for (name, body) in forms {
        let definitions = format!(
            "Counts(a) == [i \\in 1..2 |-> a' + i]\nUp(a) == {body}\n\
             Inv == ENABLED (x' = x + 1 /\\ [<<5>> EXCEPT ![1] = Up(@)] = <<6>>)"
        );
        assert_exit_codes(&[Case {
            name: &format!("let_function_{name}"),
            initial: "0",
            definitions: &definitions,
            directive: "INVARIANT Inv",
            exit_code: HOLDS,
        }]);
    }
}

/// Only `{x \in S : P}` and `{<<x, y>> \in S : P}` are filters: with parentheses or a bullet
/// before it the membership test is the value that a set map collects (#688).
#[test]
fn a_membership_test_in_parentheses_is_mapped() {
    assert_exit_codes(&[
        invariant(
            "map_parentheses",
            "Inv == {(x \\in {1}) : z \\in {2}} = {FALSE}",
            HOLDS,
        ),
        invariant(
            "map_bullet",
            "Inv == {/\\ x \\in {1} : z \\in {2}} = {FALSE}",
            HOLDS,
        ),
        invariant(
            "filter_name_in_parentheses",
            "Inv == {(a) \\in {1} : a = 1} = {1}",
            NO_PARSE,
        ),
    ]);
}

/// A junction list of one item is a conjunction or disjunction too, so an item that is no
/// Boolean is an error (#687).
#[test]
fn a_junction_list_of_one_item_takes_a_boolean() {
    assert_exit_codes(&[
        invariant("one_and", "Inv == /\\ x\n       = 0", EVALUATION_ERROR),
        invariant("one_or", "Inv == \\/ x\n       = 0", EVALUATION_ERROR),
        invariant(
            "one_named",
            "A == /\\ {1}\nInv == A = {1}",
            EVALUATION_ERROR,
        ),
        invariant(
            "one_if",
            "A == /\\ IF x = 0 THEN 1 ELSE 2\nInv == A = 1",
            EVALUATION_ERROR,
        ),
        invariant(
            "one_let",
            "A == /\\ LET y == 1 IN y\nInv == A = 1",
            EVALUATION_ERROR,
        ),
        invariant(
            "one_built_in",
            "A == \\/ Len(<<1>>)\nInv == A = 1",
            EVALUATION_ERROR,
        ),
        invariant(
            "one_call",
            "M == INSTANCE Updates WITH c <- 1\nA == /\\ M!Given\nInv == A = 1",
            EVALUATION_ERROR,
        ),
        invariant("one_formula", "Inv == /\\ \\/ x = 0", HOLDS),
        property("one_boolean", "TRUE", "Inv == \\/ x", HOLDS),
        property(
            "one_instance_box",
            "0",
            "M == INSTANCE Updates WITH c <- 1\nInv == \\/ M!Always(x # 0)",
            VIOLATED,
        ),
        property(
            "one_boolean_false",
            "FALSE",
            "Inv == /\\ x",
            PROPERTY_VIOLATED,
        ),
    ]);
}

/// A step through a disjunction of one item, an operator of an instance, has the name of the
/// definition that holds it (TLC: `<M!Stay ...>`).
#[test]
fn a_disjunction_of_one_instance_operator_keeps_the_action_name() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("reading_action_name");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Counter.tla"),
        "---- MODULE Counter ----\nEXTENDS Integers\nVARIABLE x\nAdd(k) == x' = x + k\n====\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("Reading.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    for (next, name) in [
        ("M!Add(1)", "Next"),
        ("step:: M!Add(1)", "step"),
        ("LET k == 1 IN step:: M!Add(k)", "Next"),
        ("LET Add(k) == M!Add(k) IN Add(1)", "Next"),
    ] {
        let module = format!(
            "---- MODULE Reading ----\nEXTENDS Integers\nVARIABLE x\n\
             M == INSTANCE Counter\nInit == x = 0\nNext == \\/ {next}\nInv == x < 2\n====\n"
        );
        std::fs::write(dir.join("Reading.tla"), module).unwrap();
        for engine in ["walker", "inference"] {
            let output = Command::new(env!("CARGO_BIN_EXE_tla"))
                .arg("Reading.tla")
                .env("TLA_ENGINE", engine)
                .current_dir(&dir)
                .output()
                .unwrap();
            let printed = String::from_utf8_lossy(&output.stdout);
            assert_eq!(output.status.code(), Some(VIOLATED), "{engine}: {printed}");
            assert!(
                printed.contains(&format!("--[ {name} ]-->")),
                "{engine}: {printed}"
            );
        }
    }
}

/// A step through a disjunction of one item that names an operator of an extended module, or a
/// recursive one, has that operator's name (TLC: the same names), also for a scenario.
#[test]
fn a_disjunction_of_one_operator_keeps_the_name_of_the_operator() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("reading_operator_name");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Steps.tla"),
        "---- MODULE Steps ----\nEXTENDS Integers\nVARIABLE x\nAdd(k) == x < 5 /\\ x' = x + k\n\
         One == x < 5 /\\ x' = x + 1\nEither(k) == Add(k) \\/ (x = 9 /\\ x' = x)\n====\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("Reading.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Small\n",
    )
    .unwrap();
    for (next, name) in [
        ("Next == \\/ Add(1)", "Add"),
        ("Next == \\/ One", "One"),
        ("Next == \\/ Either(1)", "Either"),
        ("Next == \\E k \\in 1..2 : \\/ Add(k)", "Add"),
        (
            "Step == \\/ Add(1)\nNext == Step \\/ (x = 9 /\\ x' = x)",
            "Add",
        ),
        (
            "Same == IF x < 5 THEN Add(1) ELSE One\nListed == \\/ IF x < 5 THEN Add(1) ELSE One\n\
             Next == Listed \\/ (x = 9 /\\ x' = x)",
            "Listed",
        ),
        ("Next == One /\\ (TRUE /\\ TRUE)", "Next"),
        (
            "RECURSIVE Rec(_)\nRec(n) == x < 5 /\\ x' = x + n\nNext == \\/ Rec(1)",
            "Rec",
        ),
    ] {
        let module = format!(
            "---- MODULE Reading ----\nEXTENDS Steps\n{next}\nInit == x = 0\nSmall == x < 3\n====\n"
        );
        std::fs::write(dir.join("Reading.tla"), module).unwrap();
        for engine in ["walker", "inference"] {
            let scenario = format!("action: {name}");
            let run = |arguments: &[&str]| {
                Command::new(env!("CARGO_BIN_EXE_tla"))
                    .arg("Reading.tla")
                    .args(arguments)
                    .env("TLA_ENGINE", engine)
                    .current_dir(&dir)
                    .output()
                    .unwrap()
            };
            let printed = String::from_utf8_lossy(&run(&[]).stdout).into_owned();
            assert!(
                printed.contains(&format!("--[ {name} ]-->")),
                "{next} {engine}: {printed}"
            );
            let pinned = run(&["--scenario", &scenario]);
            assert_eq!(pinned.status.code(), Some(0), "{next} {engine}");
        }
    }
}

/// A quantifier over a list of one item that only tests a step is no choice of steps: it gives
/// one successor, as in TLC.
#[test]
fn a_quantified_list_of_one_item_gives_one_step() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("reading_one_step");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Reading.tla"),
        "---- MODULE Reading ----\nEXTENDS Integers\nVARIABLES x, f\n\
         Init == x = 0 /\\ f = [i \\in 1..9 |-> TRUE]\n\
         Next == (x < 3 /\\ x' = x + 1 /\\ f' = f /\\ \\E n \\in 1..9 : \\/ f'[n])\n\
             \\/ (x = 3 /\\ x' = 0 /\\ f' = f)\n====\n",
    )
    .unwrap();
    std::fs::write(dir.join("Reading.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    for engine in ["walker", "inference"] {
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg("Reading.tla")
            .env("TLA_ENGINE", engine)
            .current_dir(&dir)
            .output()
            .unwrap();
        let printed = String::from_utf8_lossy(&output.stdout);
        assert!(
            printed.contains("5 states generated, 4 distinct"),
            "{engine}: {printed}"
        );
    }
}

/// A definition that the cfg names as a `PROPERTY` is not an invariant by its name (#672).
#[test]
fn a_property_is_no_invariant_by_its_name() {
    assert_exit_codes(&[
        property("property_always", "0", "Inv == [](x > 2)", VIOLATED),
        property(
            "property_eventually",
            "0",
            "Inv == <>(x > 2)",
            PROPERTY_VIOLATED,
        ),
        property(
            "property_beside_invariant",
            "0",
            "Inv == [](x = 0)\nInvOther == x = 1",
            VIOLATED,
        ),
    ]);
}

/// `[][` starts `[][A]_v` only when a subscript follows its `]` (#680).
#[test]
fn an_applied_function_can_follow_the_box() {
    let function = "Inv == [][y \\in BOOLEAN |-> y][x]";
    assert_exit_codes(&[
        property("box_function", "TRUE", function, HOLDS),
        property("box_function_false", "FALSE", function, VIOLATED),
        property("box_record", "0", "Inv == [][a |-> x = 0].a", HOLDS),
        property("box_action", "0", "Inv == [][[a |-> x' = x].a]_x", HOLDS),
        property("box_no_subscript", "0", "Inv == [][x' = x]", NO_PARSE),
        property(
            "box_case",
            "0",
            "Inv == [][CASE x = 0 -> x' = 0 [] OTHER -> x' = 1]_x",
            HOLDS,
        ),
        property(
            "box_case_value",
            "0",
            "Inv == [][x' = CASE x = 0 -> 0 [] OTHER -> 1]_x",
            HOLDS,
        ),
    ]);
}

/// The parameter of an instance is not the definition of its name that a later `INSTANCE`
/// brings in (#711).
#[test]
fn an_instance_parameter_is_read_in_its_with() {
    let fixture = "test_cases/should_pass/instance_parameter_named_as_import.tla";
    for engine in ["walker", "inference"] {
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg(fixture)
            .env("TLA_ENGINE", engine)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(HOLDS), "{engine}");
    }
}
