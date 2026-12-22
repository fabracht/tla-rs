use std::process::Command;

/// The exit code and the output of `tla` for a module `x` counts to 5 in, or whose `Init`
/// and `Next` are among `definitions`, that extends a library of recursive `LET`s.
fn run(name: &str, definitions: &str, cfg: &str) -> (Option<i32>, String) {
    let dir = std::env::temp_dir().join(format!("tla_bound_names_{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    let counter = match definitions.contains("Next ==") {
        true => "",
        false => "Init == x = 0\nNext == x < 5 /\\ x' = x + 1\n",
    };
    let module = format!(
        "---- MODULE {name} ----\nEXTENDS Naturals, {name}Lib\nVARIABLE x\n\
         {counter}{definitions}\n====\n"
    );
    let library = format!(
        r"---- MODULE {name}Lib ----
EXTENDS Naturals
Rec(P(_), n) == LET RECURSIVE R(_) R(i) == IF i = 0 THEN P(n) ELSE R(i - 1) IN R(2)
Pair(y, P(_)) == LET ok(j) == P(j) IN ok(y)
All(P(_)) == \A a \in 0..2 : P(a)
====
"
    );
    std::fs::write(dir.join(format!("{name}.tla")), module).unwrap();
    std::fs::write(dir.join(format!("{name}Lib.tla")), library).unwrap();
    std::fs::write(
        dir.join(format!("{name}.cfg")),
        format!("{cfg}\nCHECK_DEADLOCK FALSE\n"),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(format!("{name}.tla"))
        .current_dir(&dir)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output.status.code(), text)
}

const INVARIANT: &str = "INIT Init\nNEXT Next\nINVARIANT Inv";
const VIOLATED: i32 = 12;

fn assert_exit(name: &str, definitions: &str, cfg: &str, expected: i32) -> String {
    let (code, output) = run(name, definitions, cfg);
    assert_eq!(code, Some(expected), "{name}\n{output}");
    output
}

/// In `LET a(p) == ..n.. IN LET n(q) == ..`, which inlining an operator that takes a
/// `LAMBDA` makes, the `n` of `a` is the one outside.
#[test]
fn a_let_operator_reads_a_name_that_a_later_let_defines_again() {
    let twice = "Twice(F(_)) == LET n(q) == F(q) IN n(1) /\\ n(2)\n\
                 Below(n, m) == LET a(p) == n <= m + p IN Twice(LAMBDA u : a(u))\n";
    let violated = format!("{twice}Inv == \\A n \\in {{0}} : Below(x, n + 1)");
    assert_exit("LaterLetViolated", &violated, INVARIANT, VIOLATED);
    let holds = "H(F(_)) == LET i(q) == F(q) IN i(1)\n\
                 Op(i, z) == LET a(p) == i + p IN H(LAMBDA u : a(u))\n\
                 Inv == \\A i \\in {1} : Op(3, i) = 4";
    assert_exit("LaterLetHolds", holds, INVARIANT, 0);
}

#[test]
fn a_let_operator_of_an_action_reads_a_name_that_a_later_let_defines_again() {
    let action = "H(F(_)) == LET i(q) == F(q) IN i(1)\n\
                  Set(i) == LET a(p) == i' = p IN H(LAMBDA u : a(u))\n\
                  Init == x = 0\nNext == x < 5 /\\ Set(x)\nInv == x # 1";
    let output = assert_exit("LaterLetAction", action, INVARIANT, VIOLATED);
    assert!(!output.contains('$'), "{output}");
}

/// `Sum(f)` called as `Sum([i \in S |-> f[i] + 1])` binds `f` to a function of another `f`,
/// not to one that calls itself.
#[test]
fn a_function_argument_reads_the_name_of_its_parameter_outside_the_call() {
    let plus = "Sum(f) == f[1] + f[2]\n\
                Plus(f) == Sum([i \\in 1..2 |-> f[i] + 1])\n\
                Init == x = [i \\in 1..2 |-> 0]\nNext == UNCHANGED x\n";
    for (name, invariant) in [
        ("ArgumentNamedAlike", r"Plus(x) = 2"),
        ("ArgumentNamedAlikeBound", r"\A f \in {x} : Plus(f) = 2"),
    ] {
        assert_exit(name, &format!("{plus}Inv == {invariant}"), INVARIANT, 0);
    }
    let merge = "Sum(f) == f[1] + f[2]\n\
                 Merge(f, g) == Sum([i \\in 1..2 |-> f[i] + g[i]])\n\
                 Init == x = [i \\in 1..2 |-> 0]\n\
                 Next == x[1] < 3 /\\ x' = [i \\in 1..2 |-> x[1] + 1]\n\
                 Inv == \\A f \\in {x} : Merge([i \\in 1..2 |-> 1], f) = 2 + 2 * x[1]";
    assert_exit("ArgumentNamedAlikeMerge", merge, INVARIANT, 0);
}

#[test]
fn a_function_argument_of_an_action_reads_the_name_of_its_parameter_outside_the_call() {
    let store = "Store(ts) == x' = ts\n\
                 Tick(ts) == Store([p \\in 1..2 |-> (ts[p] + 1) % 3])\n\
                 Init == x = [i \\in 1..2 |-> 0]\n\
                 Next == \\E ts \\in {x} : Tick(ts)\n";
    let two = format!("{store}Inv == x[1] # 2");
    let output = assert_exit("ArgumentInAction", &two, INVARIANT, VIOLATED);
    assert!(!output.contains('$'), "{output}");
    let any = format!("{store}Inv == x[1] = x[2]");
    let output = assert_exit("ArgumentInActionHolds", &any, INVARIANT, 0);
    assert!(output.contains("Reachable states: 3"), "{output}");
}

/// The name of a value stays the function's also when a later substitution puts the
/// function in its place.
#[test]
fn a_function_argument_passed_on_reads_the_name_of_the_second_parameter() {
    let passed = "Sum(f) == f[1] + f[2]\n\
                  Via(P(_), g) == P(g)\n\
                  Plus(f) == Via(LAMBDA h : Sum(h), [i \\in 1..2 |-> f[i] + 1])\n\
                  Init == x = [i \\in 1..2 |-> 0]\nNext == UNCHANGED x\n\
                  Inv == Plus(x) = 2";
    assert_exit("ArgumentPassedOn", passed, INVARIANT, 0);
}

#[test]
fn operators_that_reuse_the_names_of_recursive_lets_are_walked_to_an_end() {
    let cfg = "SPECIFICATION Spec\nINVARIANT Bound\nPROPERTY Live";
    for (name, body) in [
        ("WalkRecursive", "Rec(ok, c)"),
        ("WalkRecursiveInLambda", "All(LAMBDA a : Rec(ok, c))"),
    ] {
        let definitions = format!(
            "Both(chk(_), a) == Pair(a, chk)\n\
             chk(c, ok(_)) == {body}\n\
             Init == x = 1\nNext == x' = 3 - x\n\
             Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
             Live == []<>(x = 1)\nBound == x < 5"
        );
        assert_exit(name, &definitions, cfg, 0);
    }
}

#[test]
fn a_let_operator_parameter_keeps_an_argument_of_that_name_apart() {
    let definitions = "c(a(_), b) == a(1)\n\
        D3(f(_)) == LET a(b) == b IN 0\n\
        D5(a, f) == LET b(k) == IF a = 1 THEN 1 ELSE D3(LAMBDA b : 3) IN c(b, 5)\n\
        D2(f, b) == f + b\n\
        Inv == x = 1 => D2(D5(x, 1), 1) = 2";
    assert_exit("LetParameter", definitions, INVARIANT, 0);
}

/// The operators of a `LET RECURSIVE` can use each other before they are defined, also
/// when an argument has one of their names.
#[test]
fn mutually_recursive_let_operators_are_told_from_the_names_of_an_argument() {
    let definitions = "Alt(F(_), n) == LET RECURSIVE a(_), b(_)\n\
              a(i) == IF i = 0 THEN F(n) ELSE b(i - 1)\n\
              b(i) == IF i = 0 THEN n ELSE a(i - 1) + 1\n\
           IN a(n)\n\
        Use(a, b) == Alt(LAMBDA i : a + b + i, 2)\n\
        Nest(b) == Alt(LAMBDA a : Alt(LAMBDA i : a + b + i, 2), 2)\n\
        Inv == Use(x, 1) = x + 4 /\\ Nest(x) = x + 6";
    assert_exit("MutuallyRecursive", definitions, INVARIANT, 0);
}

/// The names given to binders while a specification is expanded leave its actions
/// recognizable: a trace names them as the module does.
#[test]
fn the_actions_of_an_expanded_specification_keep_their_names() {
    let actions = "Fill(j) == x' = x + j\n\
                   Empty(j) == x = 3 /\\ x' = j - j\n\
                   Init == x = 0\n\
                   Next == \\E j \\in {1} : Fill(j) \\/ Empty(j)\n\
                   Inv == x # 2";
    for (name, specification) in [
        ("ActionsWritten", "Init /\\ [][Next]_x"),
        ("ActionsInLet", "LET v == x IN Init /\\ [][Next]_v"),
    ] {
        let definitions = format!("{actions}\nSpec == {specification}");
        let cfg = "SPECIFICATION Spec\nINVARIANT Inv";
        let output = assert_exit(name, &definitions, cfg, VIOLATED);
        assert_eq!(output.matches("[ Fill ]").count(), 2, "{output}");
    }
}

/// An operator argument can bring a call of a `LET` operator into another operator, which
/// then has the names that `LET` operator reads for something else.
#[test]
fn a_let_operator_called_inside_another_operator_reads_its_own_names() {
    let recursive = "Op(G(_), m) == LET RECURSIVE a(_), b(_)\n\
              a(i) == IF i = 0 THEN G(m) ELSE b(i - 1)\n\
              b(i) == IF i = 0 THEN m + 1 ELSE a(i - 1)\n\
           IN G(a(1))\n\
        Oq(G(_), m) == LET RECURSIVE a(_), b(_)\n\
              a(i) == IF i = 0 THEN G(m) ELSE b(i - 1)\n\
              b(i) == IF i = 0 THEN m ELSE a(i - 1)\n\
           IN G(m)\n\
        P(k) == Op(LAMBDA u : Oq(LAMBDA v : u, u), k)\n\
        Inv == P(x) # 2";
    assert_exit("LetOperatorRecursive", recursive, INVARIANT, VIOLATED);
    let nested = "Op(G(_), m) == LET b(i) == m\n\
              a(i) == b(i) + 1\n\
           IN G(a(1))\n\
        Oq(G(_), j) == LET b(i) == G(j) IN b(1)\n\
        P(k) == Op(LAMBDA u : Oq(LAMBDA v : u, 5), k)\n\
        Inv == P(x) = x + 1";
    assert_exit("LetOperatorNested", nested, INVARIANT, 0);
    let parameter = "Given(G(_), m) == G(m)\n\
        Reads(G(_), m) == LET a(i) == m IN G(a(1))\n\
        Inv == Reads(LAMBDA u : Given(LAMBDA v : u, 7), x) = x";
    assert_exit("LetOperatorParameter", parameter, INVARIANT, 0);
}

/// The name of a `LET` operator given as an argument stands for that operator, whatever the
/// parameter it is given for is called.
#[test]
fn a_let_operator_is_an_argument_under_the_name_of_what_it_reads() {
    let definitions = "Apply(a(_), b) == a(b)\n\
        Plus(f, b) == f + b\n\
        Reads(a, c) == LET b(k) == a + k IN Apply(b, c)\n\
        Inv == Plus(Reads(x, 5), 1) = x + 6";
    assert_exit("LetOperatorArgument", definitions, INVARIANT, 0);
}

/// An action that is a call of a `LET` operator is named as the module names the operator.
#[test]
fn the_action_of_a_let_operator_has_its_written_name() {
    let definitions = "Step(m) == LET RECURSIVE a(_), b(_)\n\
              a(i) == IF i = 0 THEN x' = m + 1 ELSE b(i - 1)\n\
              b(i) == IF i = 0 THEN x' = m + 2 ELSE a(i - 1)\n\
           IN a(2) \\/ b(2)\n\
        Init == x = 1\n\
        Next == Step(x)\n\
        Inv == x < 3";
    let output = assert_exit("LetOperatorAction", definitions, INVARIANT, VIOLATED);
    let named = output.contains("--[ a ]-->") || output.contains("--[ b ]-->");
    assert!(named && !output.contains('$'), "{output}");
}
