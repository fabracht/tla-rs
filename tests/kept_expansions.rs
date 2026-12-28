//! Actions whose parts the walker works out once for a run and uses again in every state,
//! where the scope of a part or the state decides what it means. The numbers of states
//! generated and found are those of TLC 1.8.0.

use std::process::Command;

/// Asserts that the module `Spec`, whose text is `root` between its header and its end, has
/// `generated` and `distinct` states among the modules `others` of `(name, text)`.
fn assert_states(
    name: &str,
    root: &str,
    others: &[(&str, &str)],
    generated: usize,
    distinct: usize,
) {
    let dir = std::env::temp_dir().join(format!("tla_kept_expansions_{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    for (module, text) in others.iter().chain(&[("Spec", root)]) {
        std::fs::write(
            dir.join(format!("{module}.tla")),
            format!("---- MODULE {module} ----\n{text}\n====\n"),
        )
        .unwrap();
    }
    std::fs::write(
        dir.join("Spec.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("Spec.tla")
        .env_remove("TLA_ENGINE")
        .current_dir(&dir)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let text = String::from_utf8_lossy(&output.stdout);
    let counts = format!("{generated} states generated, {distinct} distinct states found");
    assert!(text.contains(&counts), "{name}: {counts}\n{text}");
}

/// The body of a `LET` operator reads the value the quantifier around it has in this step.
#[test]
fn let_operator_reads_quantified() {
    assert_states(
        "let_operator_reads_quantified",
        r"EXTENDS Integers, Sequences, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Next == \E i \in 1..3 : LET Set(v) == x' = v + i IN (Set(x) \/ Set(y)) /\ y' = i /\ x < 4",
        &[],
        43,
        13,
    );
}

/// One call, `F(x)`, is of another `LET` operator in each disjunct.
#[test]
fn same_call_two_let_scopes() {
    assert_states(
        "same_call_two_let_scopes",
        r"EXTENDS Integers, Sequences, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step(F(_)) == x' = F(x) /\ y' = F(y) /\ x < 9
Next == \/ LET G(a) == a + 1 IN Step(G)
        \/ LET G(a) == a + 2 IN Step(G)",
        &[],
        19,
        11,
    );
}

/// The operator binds the name of the argument.
#[test]
fn argument_named_as_bound() {
    assert_states(
        "argument_named_as_bound",
        r"EXTENDS Integers, Sequences, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Add(i) == \E j \in 1..2 : x' = x + 3 * i + j /\ y' = j
Next == x < 12 /\ \E j \in 0..1 : Add(j)",
        &[],
        89,
        31,
    );
}

/// A recursive action is another formula at each depth.
#[test]
fn recursive_action() {
    assert_states(
        "recursive_action",
        r"EXTENDS Integers, Sequences, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
RECURSIVE R(_)
R(n) == IF n = 0 THEN x' = x + 1 /\ y' = 0 ELSE (R(n - 1) \/ (x' = x + n /\ y' = n))
Next == x < 6 /\ R(2)",
        &[],
        46,
        19,
    );
}

/// How deep the recursion goes depends on the state.
#[test]
fn recursion_from_state() {
    assert_states(
        "recursion_from_state",
        r"EXTENDS Integers, Sequences, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
RECURSIVE R(_)
R(n) == IF n = 0 THEN x' = x + 1 ELSE R(n - 1)
Next == x < 6 /\ R(x) /\ y' = x",
        &[],
        7,
        7,
    );
}

/// The definition of a `LET` name is a primed variable.
#[test]
fn let_value_primes() {
    assert_states(
        "let_value_primes",
        r"EXTENDS Integers, Sequences, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Next == LET next == x' IN x' \in {x + 1, x + 2} /\ y' = next /\ next < 6",
        &[],
        10,
        6,
    );
}

/// A `LET` in an operator called with several arguments.
#[test]
fn let_in_two_calls() {
    assert_states(
        "let_in_two_calls",
        r"EXTENDS Integers, Sequences, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Move(d) == LET to == x + d IN to \in 0..5 /\ x' = to /\ UNCHANGED y
Next == Move(1) \/ Move(-1) \/ (Move(2) /\ y = 0) \/ (y' = 1 - y /\ UNCHANGED x)",
        &[],
        37,
        12,
    );
}

/// An argument used so often that it is given its value in each state.
#[test]
fn long_argument() {
    assert_states(
        "long_argument",
        r"EXTENDS Integers, Sequences, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Dbl(a) == x' = (a + a + a + a) % 7 /\ y' = a
Next == Dbl((x + y + 1) % 5)",
        &[],
        3,
        2,
    );
}

/// The disjuncts under a `\A` for each element.
#[test]
fn forall_over_calls() {
    assert_states(
        "forall_over_calls",
        r"EXTENDS Integers
VARIABLE f
Init == f = [i \in 1..2 |-> 0]
Set(i, v) == v < 3 /\ f'[i] = v
Next == /\ f' \in [1..2 -> 0..2]
        /\ \A i \in 1..2 : \/ f'[i] = f[i]
                           \/ f'[i] = f[i] + 1",
        &[],
        26,
        9,
    );
}

/// One action as a step and under `ENABLED`.
#[test]
fn enabled_beside_step() {
    assert_states(
        "enabled_beside_step",
        r"EXTENDS Integers, Sequences, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Up == x < 3 /\ x' = x + 1 /\ UNCHANGED y
Next == Up \/ (~ENABLED Up /\ x' = 0 /\ y' = y + 1 /\ y < 2)",
        &[],
        12,
        12,
    );
}

/// `UNCHANGED` of a definition that lists a variable twice.
#[test]
fn unchanged_of_definition() {
    assert_states(
        "unchanged_of_definition",
        r"EXTENDS Integers, Sequences, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Pair == <<y, y>>
Next == x < 3 /\ x' = x + 1 /\ UNCHANGED Pair",
        &[],
        4,
        4,
    );
}

/// Two instances of one module, each with its own substitutions.
#[test]
fn two_instances() {
    assert_states(
        "two_instances",
        r"EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
A == INSTANCE M WITH v <- x, D <- 1
B == INSTANCE M WITH v <- y, D <- 4
Next == \/ \E n \in 1..2 : A!Step(n) /\ UNCHANGED y
        \/ B!Step(1) /\ UNCHANGED x",
        &[(
            "M",
            r"EXTENDS Integers
VARIABLE v
CONSTANT D
Step(n) == LET to == v + n * D IN to < 9 /\ v' = to",
        )],
        64,
        27,
    );
}

/// An instance whose parameter is another number in each step.
#[test]
fn parameterized() {
    assert_states(
        "parameterized",
        r"EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
A(D) == INSTANCE M WITH v <- x
Next == \/ \E d \in 1..3 : A(d)!Step(d) /\ UNCHANGED y
        \/ y' = 1 /\ y = 0 /\ UNCHANGED x",
        &[(
            "M",
            r"EXTENDS Integers
VARIABLE v
CONSTANT D
Step(n) == LET to == v + n * D IN to < 9 /\ v' = to",
        )],
        36,
        18,
    );
}

/// An instance declared in a `LET` that `Next` does not use.
#[test]
fn let_instance_unused() {
    assert_states(
        "let_instance_unused",
        r"EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Unused(D) == LET I == INSTANCE M IN I!Val
Add(a) == x + a < 9 /\ x' = x + a
Next == \E D \in 1..3 : Add(D) /\ y' = D",
        &[(
            "M",
            r"EXTENDS Integers
CONSTANT D
Val == D + 1",
        )],
        49,
        22,
    );
}

/// An instance declared in a `LET` of the action, which reads its parameter.
#[test]
fn let_instance_in_action() {
    assert_states(
        "let_instance_in_action",
        r"EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Add(D) == LET I == INSTANCE M IN x + I!Val < 9 /\ x' = x + I!Val
Next == \E D \in 1..3 : Add(D) /\ y' = D",
        &[(
            "M",
            r"EXTENDS Integers
CONSTANT D
Val == D + 1",
        )],
        23,
        16,
    );
}

/// Operators of an instance with `LET` values and operators, called with constants and with a
/// bound variable.
#[test]
fn operators_of_an_instance() {
    assert_states(
        "operators_of_an_instance",
        r"EXTENDS Integers
VARIABLE x
Init == x = [i \in 1..4 |-> 0]
I == INSTANCE M WITH v <- x
Next == I!Nxt \/ \E p \in 1..2 : I!Two(p, p + 1)",
        &[(
            "M",
            r"EXTENDS Integers
VARIABLE v
Stp(p, d) == LET n == (v[p] + d) % 4 IN LET G(a) == (a + d) % 4 IN
    /\ v[p] < 3 /\ G(n) # 11 /\ v' = [v EXCEPT ![p] = n]
Two(p, q) == Stp(p, 1) \/ (p # q /\ Stp(q, 2)) \/ Stp(p, 3)
Nxt == Two(1, 2) \/ Two(2, 3) \/ Two(3, 4) \/ Two(4, 1)",
        )],
        3457,
        256,
    );
}

/// One call of an instance's operator whose argument is another `LET` operator, and one whose
/// argument is an operator, in two scopes.
#[test]
fn instance_called_with_operators_of_two_scopes() {
    assert_states(
        "instance_called_with_operators_of_two_scopes",
        r"EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
I == INSTANCE M WITH v <- x
Via(F(_)) == I!Step(F) /\ y' = F(y) % 3
Next == \/ LET G(a) == a + 1 IN Via(G)
        \/ LET G(a) == a + 2 IN Via(G)
        \/ LET G(a) == a + 1 IN I!Put(G(x)) /\ y' = 0
        \/ LET G(a) == a + 3 IN I!Put(G(x)) /\ y' = 1",
        &[(
            "M",
            r"EXTENDS Integers
VARIABLE v
Step(F(_)) == v < 7 /\ v' = F(v)
Put(e) == e < 9 /\ v' = e",
        )],
        73,
        24,
    );
}
