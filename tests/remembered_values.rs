//! Invariants whose conjuncts are not evaluated again with values they were TRUE with, and
//! expressions whose value is kept while the variables they read do not change. The outcomes and
//! the numbers of states are those of TLC 1.8.0.

use std::process::Command;

const HEADER: &str = r"EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x, y, s
Init == x = 0 /\ y = 0 /\ s = {}
Next == \/ x < 5 /\ x' = x + 1 /\ UNCHANGED <<y, s>>
        \/ y < 5 /\ y' = y + 1 /\ UNCHANGED <<x, s>>
        \/ Cardinality(s) < 2 /\ s' = s \cup {x} /\ UNCHANGED <<x, y>>
";

/// What a run of `Spec` prints and its exit code, with `definitions` after [`HEADER`].
fn run(name: &str, definitions: &str, cfg: &str) -> (Option<i32>, String) {
    run_with(name, HEADER, definitions, cfg)
}

fn run_with(name: &str, header: &str, definitions: &str, cfg: &str) -> (Option<i32>, String) {
    let dir = std::env::temp_dir().join(format!("tla_remembered_values_{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    let module = format!("---- MODULE Spec ----\n{header}{definitions}\n====\n");
    std::fs::write(dir.join("Spec.tla"), module).unwrap();
    let cfg = format!("CHECK_DEADLOCK FALSE\n{cfg}\n");
    std::fs::write(dir.join("Spec.cfg"), cfg).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("Spec.tla")
        .env_remove("TLA_ENGINE")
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

/// Asserts the exit code of [`run`] and that it prints `expected`.
fn assert_run(name: &str, definitions: &str, cfg: &str, exit_code: i32, expected: &str) {
    let (code, text) = run(name, definitions, cfg);
    assert_eq!(code, Some(exit_code), "{name}: {text}");
    assert!(text.contains(expected), "{name}: {expected}\n{text}");
}

const PLAIN: &str = "INIT Init\nNEXT Next\n";

/// A conjunct that was TRUE with each value of `x` and of `y` is FALSE with a pair of them.
#[test]
fn conjunct_of_two_variables_is_violated() {
    assert_run(
        "two_variables",
        r"Inv == x \in 0..5 /\ y \in 0..5 /\ (x + y < 9 \/ s = {})",
        &format!("{PLAIN}INVARIANT Inv"),
        12,
        "(Inv) violated",
    );
}

/// The operators and functions a conjunct uses read variables that its text does not name.
#[test]
fn conjunct_reads_variables_through_definitions() {
    assert_run(
        "through_definitions",
        r"Sum == x + y
RECURSIVE Below(_)
Below(n) == IF n = 0 THEN Sum ELSE Below(n - 1)
Down[n \in 0..2] == IF n = 0 THEN Sum ELSE Down[n - 1]
Inv == x < 6 /\ Below(2) < 11 /\ Down[2] < 10",
        &format!("{PLAIN}INVARIANT Inv"),
        12,
        "(Inv) violated",
    );
}

/// A conjunct that has no value in some state stops the search there.
#[test]
fn conjunct_without_a_value() {
    assert_run(
        "without_a_value",
        r"Inv == y < 6 /\ <<1, 2, 3, 4, 5>>[x + 1] > 0",
        &format!("{PLAIN}INVARIANT Inv"),
        76,
        "out of bounds",
    );
}

/// A conjunct that prints does so in each of the 372 states.
#[test]
fn conjunct_that_prints_is_evaluated_in_each_state() {
    let (code, text) = run(
        "prints",
        r#"Inv == x < 6 /\ PrintT("seen")"#,
        &format!("{PLAIN}INVARIANT Inv"),
    );
    assert_eq!(code, Some(0), "{text}");
    let printed = text
        .lines()
        .filter(|line| line.ends_with("\"seen\""))
        .count();
    assert_eq!(printed, 372, "{text}");
    assert!(text.contains(" 372 distinct states found"), "{text}");
}

/// A set that reads `s` is kept from one state to the next and made again when `s` changes.
#[test]
fn kept_set_follows_a_variable() {
    assert_run(
        "follows",
        r"Largest == CHOOSE m \in s \cup {0} : \A o \in s : o <= m
Halves == {h \in SUBSET s : Cardinality(h) * 2 = Cardinality(s)}
Inv == \A i \in s : i <= Largest /\ (Halves = {} \/ Cardinality(Halves) # 1 \/ s = {})
Few == Cardinality(Halves) < 2",
        &format!("{PLAIN}INVARIANTS Inv Few"),
        12,
        "(Few) violated",
    );
}

const PROCESSES: &str = r#"EXTENDS Integers, TLC
VARIABLES pc, num, next
P == 1..3
Init == pc = [i \in P |-> "idle"] /\ num = [i \in P |-> 0] /\ next = [i \in P |-> i]
Step(i) == \/ pc[i] = "idle" /\ pc' = [pc EXCEPT ![i] = "wait"] /\ UNCHANGED <<num, next>>
           \/ pc[i] = "wait" /\ num[i] < 2 /\ num' = [num EXCEPT ![i] = @ + 1] /\ UNCHANGED <<pc, next>>
           \/ pc[i] = "wait" /\ next[i] = i /\ next' = [next EXCEPT ![i] = (i % 3) + 1] /\ UNCHANGED <<pc, num>>
Next == \E i \in P : Step(i)
Behind(i, j) == num[i] <= num[j] \/ pc[j] = "idle"
"#;

/// Each invariant reads other entries of the functions: that of a bound process, that of the
/// process another entry names, or those an operator or a `LET` reads.
#[test]
fn conditions_are_remembered_by_the_entries_they_read() {
    let cases = [
        ("holds", r#"\A i \in P : pc[i] = "idle" => num[i] = 0"#, 0),
        ("entry", r#"\A i \in P : pc[i] = "wait" => num[i] < 2"#, 12),
        (
            "entry_of_entry",
            r"\A i \in P : next[i] # i => (num[next[i]] < 2 \/ num[i] < 2)",
            12,
        ),
        (
            "operator",
            r"\A i \in P : next[i] # i => Behind(i, next[i])",
            12,
        ),
        (
            "operator_holds",
            r#"\A i \in P : (num[i] = 2 /\ pc[i] = "idle") => Behind(i, next[i])"#,
            0,
        ),
        (
            "let",
            r"\A i \in P : LET j == next[i] IN j # i => num[i] + num[j] < 4",
            12,
        ),
        (
            "entry_beside_the_whole",
            r"\A i \in P : num[i] <= num[1 + 0]",
            12,
        ),
        (
            "nested_entry_beside_the_whole",
            r"\A i \in P : next = <<1, 2, 3>> \/ num[next[i]] < 2",
            12,
        ),
        (
            "two_names",
            r"\A i, j \in P : i # j => (num[i] + num[j] < 4 \/ next[1] = 1)",
            12,
        ),
    ];
    for (name, invariant, exit_code) in cases {
        let cfg = format!("{PLAIN}INVARIANT Inv");
        let (code, text) = run_with(name, PROCESSES, &format!("Inv == {invariant}"), &cfg);
        assert_eq!(code, Some(exit_code), "{name}: {text}");
    }
}

/// The states a `CONSTRAINT` leaves out are those where it is FALSE, by the entries it reads.
#[test]
fn a_constraint_is_remembered_by_the_entries_it_reads() {
    let few = r#"Few == \A i \in P : pc[i] = "wait" => num[i] + num[next[i]] < 3"#;
    let cfg = format!("{PLAIN}CONSTRAINT Few");
    let (code, text) = run_with("constraint", PROCESSES, few, &cfg);
    assert_eq!(code, Some(0), "{text}");
    assert!(text.contains(" 161 distinct states found"), "{text}");
}

/// The union of `Upto(n)` is evaluated for `n - 1` while it is for `n`: the value it is kept
/// with is that of the argument it was found for.
#[test]
fn a_recursive_operator_keeps_the_value_of_each_argument() {
    let definitions = r"RECURSIVE Upto(_)
Upto(n) == IF n = 0 THEN {0} ELSE {n} \cup UNION {Upto(m) : m \in {n - 1}}
Holds == Cardinality(Upto(3)) = 4 /\ Cardinality(Upto(x)) = x + 1
Fails == x < 3 \/ (Cardinality(Upto(x)) = x + 1 /\ Cardinality(Upto(1)) # 2)";
    for (invariant, exit_code, expected) in [
        ("Holds", 0, "No errors found"),
        ("Fails", 12, "(Fails) violated"),
    ] {
        let cfg = format!("{PLAIN}INVARIANT {invariant}");
        let name = format!("recursive_{invariant}");
        assert_run(&name, definitions, &cfg, exit_code, expected);
    }
}

/// `Trace` differs between two paths to one state, so a condition with it is evaluated again.
#[test]
fn a_condition_over_the_path_is_not_remembered_by_the_state() {
    let header = r"EXTENDS Integers, Sequences, TLC, TLCExt
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x < 6 /\ x' = x + 1 /\ y' = y
        \/ y < 6 /\ y' = y + 1 /\ x' = x
        \/ x' = 0 /\ y' = 0
";
    let definitions = r"Path == Trace
Short == Len(Path) < 5
Inv == Len(Path) = x + y + 1";
    let cfg = format!("{PLAIN}INVARIANT Inv\nCONSTRAINT Short");
    let (code, text) = run_with("path", header, definitions, &cfg);
    assert_eq!(code, Some(12), "{text}");
    assert!(text.contains(" 10 distinct states found"), "{text}");
}

/// The value of an instance in a `LET` belongs to the element that its `WITH` reads.
#[test]
fn the_with_of_an_instance_in_a_let_is_read() {
    let header = r"EXTENDS Integers, FiniteSets
VARIABLES f, z
---- MODULE Bound ----
EXTENDS Integers
CONSTANT n
VARIABLE f
Ok == f[n] < 3
====
P == 1..3
Init == f = [i \in P |-> 0] /\ z = 0
Next == \/ \E i \in P : f[i] < i + 1 /\ f' = [f EXCEPT ![i] = @ + 1] /\ z' = z
        \/ z < 3 /\ z' = z + 1 /\ f' = f
";
    let condition = r"All == \A i \in P : LET I == INSTANCE Bound WITH n <- i IN I!Ok";
    let cfg = format!("{PLAIN}INVARIANT All");
    let (code, text) = run_with("let_instance_invariant", header, condition, &cfg);
    assert_eq!(code, Some(12), "{text}");
    let cfg = format!("{PLAIN}CONSTRAINT All");
    let (code, text) = run_with("let_instance_constraint", header, condition, &cfg);
    assert_eq!(code, Some(0), "{text}");
    assert!(text.contains(" 108 distinct states found"), "{text}");
}

/// An operator that a fold applies is looked into for what it reads and prints.
#[test]
fn an_operator_given_to_a_fold_is_read() {
    let header = r"EXTENDS Integers, TLC, FiniteSetsExt
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x < 20 /\ x' = x + 1 /\ y' = y
        \/ y < 20 /\ y' = y + 1 /\ x' = x
";
    let definitions = r#"Plus(a, b) == a + b + x
Shown(a, b) == IF PrintT("seen") THEN a + b ELSE 0
Few == FoldSet(Plus, 0, {1, 2}) < 20
---- MODULE Sums ----
EXTENDS FiniteSetsExt
Total(op(_, _)) == FoldSet(op, 0, {1, 2})
====
I == INSTANCE Sums
Also == I!Total(Plus) < 20
---- MODULE Adding ----
EXTENDS Integers, FiniteSetsExt
VARIABLE v
Adds(a, b) == a + b + v
Small == FoldSet(Adds, 0, {1, 2}) < 20
====
J == INSTANCE Adding WITH v <- x
Own == J!Small
Sum == FoldSet(Shown, 0, {1}) = 1"#;
    for (directive, exit_code, expected) in [
        ("INVARIANT Few", 12, "(Few) violated"),
        ("INVARIANT Also", 12, "(Also) violated"),
        ("INVARIANT Own", 12, "(Own) violated"),
        ("CONSTRAINT Few", 0, " 189 distinct states found"),
        ("CONSTRAINT Own", 0, " 189 distinct states found"),
    ] {
        let cfg = format!("{PLAIN}{directive}");
        let (code, text) = run_with(
            &format!("fold_{}", directive.replace(' ', "_")),
            header,
            definitions,
            &cfg,
        );
        assert_eq!(code, Some(exit_code), "{directive}: {text}");
        assert!(text.contains(expected), "{directive}: {text}");
    }
    let cfg = format!("{PLAIN}INVARIANT Sum");
    let (_, text) = run_with("fold_prints", header, definitions, &cfg);
    assert_eq!(text.matches("\"seen\"").count(), 441, "{text}");
}

/// An operator of another module stands for a parameter that a built-in operator applies.
#[test]
fn an_operator_of_another_module_given_to_an_operator_is_read() {
    let header = r"EXTENDS Integers, TLC, FiniteSetsExt
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x < 20 /\ x' = x + 1 /\ y' = y
        \/ y < 20 /\ y' = y + 1 /\ x' = x
";
    let definitions = r"---- MODULE Adding ----
EXTENDS Integers
VARIABLE v
Adds(a, b) == a + b + v
====
INSTANCE Adding WITH v <- x
Total(op(_, _)) == FoldSet(op, 0, {1, 2})
Given == Total(Adds) < 20";
    for (directive, exit_code, expected) in [
        ("INVARIANT Given", 12, "(Given) violated"),
        ("CONSTRAINT Given", 0, " 189 distinct states found"),
    ] {
        let cfg = format!("{PLAIN}{directive}");
        let name = format!("given_{}", directive.replace(' ', "_"));
        let (code, text) = run_with(&name, header, definitions, &cfg);
        assert_eq!(code, Some(exit_code), "{directive}: {text}");
        assert!(text.contains(expected), "{directive}: {text}");
    }
}

/// `Edges` is the same set for each of the 20,000 nodes of an `ASSUME`. Made again for each, it
/// takes minutes.
#[test]
fn an_assume_makes_a_set_it_uses_for_each_element_once() {
    let header = "EXTENDS Integers, TLC\n";
    let definitions = r"Nodes == 1..20000
Edges == {<<n, (n * 2) % 20001>> : n \in Nodes} \cup {<<n, (n * 3) % 20001>> : n \in Nodes}
HasBoth(E, n) == \A k \in {2, 3} : \E e \in {<<n, (n * k) % 20001>>, <<n, 0>>} : e \in E
ASSUME \A n \in Nodes : HasBoth(Edges, n)";
    let started = std::time::Instant::now();
    let (code, text) = run_with("assumed_edges", header, definitions, "");
    assert_eq!(code, Some(0), "{text}");
    assert!(started.elapsed().as_secs() < 60, "{text}");
}

/// Whether a value is in a `UNION` of sets such as `SUBSET S` is found without building them, also
/// where they read the state. Building those of `subsets`, `constant` and `in_none` takes minutes.
/// The constant one of `not_comparable` is built, but not for each of the values.
#[test]
fn membership_in_a_union_is_tested_in_its_members() {
    let started = std::time::Instant::now();
    for (name, definitions, exit_code, expected) in [
        (
            "subsets",
            r"Inv == {x + 30} \in UNION {SUBSET (1..(n + x)) : n \in 1..40}",
            0,
            "No errors found",
        ),
        (
            "constant",
            r"Inv == {30} \in UNION {SUBSET (1..n) : n \in 1..40}",
            0,
            "No errors found",
        ),
        (
            "through_a_definition",
            "Sets == UNION {SUBSET (1..(30 + x)), SUBSET {50, x}}\nInv == {x + 30} \\in Sets",
            0,
            "No errors found",
        ),
        (
            "in_none",
            r"Inv == {x + 41} \notin UNION {SUBSET (1..(n + x)) : n \in 1..40}",
            0,
            "No errors found",
        ),
        (
            "in_none_later",
            r"Inv == {33 - x} \in UNION {SUBSET (x..n) : n \in 30..32}",
            12,
            "(Inv) violated",
        ),
        (
            "not_comparable",
            r"Big == UNION {[1..6 -> 1..6], [a : 1..3]}
Inv == \A k \in 1..1000 : <<x + k, 1>> \notin Big",
            0,
            "No errors found",
        ),
    ] {
        let name = format!("union_{name}");
        let cfg = format!("{PLAIN}INVARIANT Inv");
        assert_run(&name, definitions, &cfg, exit_code, expected);
    }
    let elapsed = started.elapsed();
    assert!(elapsed.as_secs() < 60, "{elapsed:?}");
}

/// A `UNION` tested in its members has the elements and the errors that it has when it is built.
#[test]
fn a_union_tested_in_its_members_is_the_one_that_is_built() {
    for (name, definitions, exit_code, expected) in [
        (
            "kinds",
            r"Inv == /\ <<1, x>> \in UNION {SUBSET (0..x), [1..2 -> 0..(x + 1)], Seq({9})}
       /\ {x} \in UNION {SUBSET (0..x), [1..2 -> 0..x]}",
            0,
            "No errors found",
        ),
        (
            "listed_too",
            r"Pairs == UNION {[1..n -> 0..1] : n \in 1..2}
Inv == <<1, 0>> \in Pairs /\ Cardinality(Pairs) = 6 /\ <<1, 2>> \notin Pairs",
            0,
            "No errors found",
        ),
        (
            "empty",
            r"Inv == x \notin UNION {[1..n -> 1..0] : n \in 1..2}",
            0,
            "No errors found",
        ),
        (
            "incomparable",
            r"Inv == x \notin UNION {SUBSET (0..n) : n \in x..2}",
            75,
            "Attempted to check equality of the set",
        ),
        (
            "error_in_a_codomain",
            r"Inv == <<1>> \in UNION {[1..n -> 1..(6 \div (n - 2 + x - x))] : n \in 1..3}",
            75,
            "ivision by zero",
        ),
        (
            "error_in_a_field",
            r"Inv == [a |-> 1] \in UNION {[a : 1..2], [a : 1..2, b : 1..(1 \div (x - x))]}",
            75,
            "ivision by zero",
        ),
        (
            "effect_in_a_codomain",
            r"Count(n) == IF TLCSet(1, TLCGet(1) + n) THEN 1..2 ELSE {}
Inv == TLCSet(1, x - x) /\ <<1>> \in UNION {[1..n -> Count(n)] : n \in 1..3} /\ TLCGet(1) = 6",
            0,
            "No errors found",
        ),
        (
            "error_in_another_member",
            r"Inv == {1} \in UNION {SUBSET (1..(6 \div n)) : n \in 0..x + 1}",
            75,
            "ivision by zero",
        ),
    ] {
        let name = format!("union_as_built_{name}");
        let cfg = format!("{PLAIN}INVARIANT Inv");
        assert_run(&name, definitions, &cfg, exit_code, expected);
    }
}
