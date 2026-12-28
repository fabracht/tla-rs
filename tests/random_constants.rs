//! A constant definition that makes a random choice has one value for the whole run, in the
//! states, the invariants and the properties, on both state engines.

use std::process::Command;

const PICKS: &str = "---- MODULE Picks ----
EXTENDS Integers, TLC
CONSTANT n
Pick == RandomElement(1..n)
Twice == Pick * 2
====
";

const SHARED: &str = "---- MODULE Shared ----
EXTENDS Integers, TLC
Far == RandomElement(1..100000)
Large == 100000
Of(S) == RandomElement(S)
Chosen[i \\in 0..2] == IF i = 0 THEN RandomElement(1..100000) ELSE Chosen[i - 1]
====
";

/// A definition that reads the constant of the module it extends only through an operator.
const THROUGH: &str = "---- MODULE Through ----
EXTENDS Base
Pick == Take(0)
Chain[i \\in 0..2] == IF i = 0 THEN RandomElement({n}) ELSE Chain[i - 1]
In == RandomElement({[i \\in 1..14 |-> n] \\in S})
====
";

const BASE: &str = "---- MODULE Base ----
EXTENDS Integers, TLC
CONSTANTS n, S
Take(k) == RandomElement({n + k})
====
";

/// Its unnamed instance has the constant of the instance that it is in.
const AROUND: &str = "---- MODULE Around ----
EXTENDS Integers
CONSTANT m
INSTANCE Picks WITH n <- 100000 + m
INSTANCE Base WITH n <- m, S <- {}
Own == Take(0)
====
";

const USERS: &str = "---- MODULE Users ----
EXTENDS Shared
Again == Far
====
";

/// `y` is `D` in every state, which is said by an invariant and by a property.
const USES: &str = r"Init == x = 0 /\ y = D
Next == x < 5 /\ x' = x + 1 /\ y' = D
Same == y = D /\ Also
Live == <>(y = D /\ x = 5)
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)";

/// Checks [`USES`] with `definitions`, which define `D` and `Also`, and returns what each
/// engine prints.
fn outputs(name: &str, definitions: &str, constants: &str) -> [String; 2] {
    ["walker", "inference"].map(|engine| {
        let dir = std::env::temp_dir().join(format!("tla_random_constants_{name}_{engine}"));
        std::fs::create_dir_all(&dir).unwrap();
        let root = format!(
            "---- MODULE Root ----\nEXTENDS Integers, FiniteSets, TLC, Shared\nVARIABLES x, y\n\
             {definitions}\n{USES}\n====\n"
        );
        let cfg = format!(
            "SPECIFICATION Spec\nINVARIANT Same\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n{constants}\n"
        );
        for (file, text) in [
            ("Root.tla", root.as_str()),
            ("Root.cfg", &cfg),
            ("Picks.tla", PICKS),
            ("Shared.tla", SHARED),
            ("Users.tla", USERS),
            ("Base.tla", BASE),
            ("Around.tla", AROUND),
            ("Through.tla", THROUGH),
        ] {
            std::fs::write(dir.join(file), text).unwrap();
        }
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg("Root.tla")
            .env("TLA_ENGINE", engine)
            .current_dir(&dir)
            .output()
            .unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        let text = String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned();
        assert_eq!(output.status.code(), Some(0), "{name} {engine}: {text}");
        let counts = "6 states generated, 6 distinct states found";
        assert!(text.contains(counts), "{name} {engine}: {text}");
        text
    })
}

#[test]
fn a_random_constant_has_one_value() {
    for (name, definitions) in [
        ("plain", "D == RandomElement(1..100000)\nAlso == TRUE"),
        (
            "used_by_another",
            "Z == RandomElement(1..100000)\nD == Z + 1\nC == D + Z\nAlso == D = Z + 1 /\\ C = Z * 2 + 1",
        ),
        (
            "through_an_operator",
            "Take(S) == RandomElement(S)\nD == Take(1..100000)\nAlso == D = D",
        ),
        (
            "through_an_extended_operator",
            "D == Of(1..100000) + 1\nAlso == D = D",
        ),
        (
            "function",
            "F == [i \\in 1..9 |-> RandomElement(1..100000)]\nD == F[1]\nAlso == F = F /\\ F[1] # F[2]",
        ),
        (
            "function_that_applies_itself",
            "F[i \\in 0..9] == IF i = 0 THEN RandomElement(1..100000) ELSE F[i - 1] + 1\n\
             D == F[9]\nAlso == D = F[0] + 9",
        ),
        (
            "in_a_set_too_large_to_build",
            "Z == RandomElement(2..9)\nF == [1..40 -> 1..Z]\nD == Z\nAlso == [i \\in 1..40 |-> 2] \\in F",
        ),
        ("extended", "D == Far\nAlso == D = Far"),
        (
            "of_an_extended_constant",
            "D == RandomElement(1..Large)\nAlso == TRUE",
        ),
    ] {
        outputs(name, definitions, "");
    }
}

#[test]
fn a_random_constant_of_an_instance_has_one_value() {
    for (name, definitions) in [
        (
            "named",
            "I == INSTANCE Picks WITH n <- 100000\nD == I!Twice\nAlso == D = I!Pick * 2",
        ),
        (
            "of_a_random_constant",
            "Z == RandomElement({50000, 100000})\nI == INSTANCE Picks WITH n <- Z\nD == I!Pick\nAlso == D <= Z",
        ),
        (
            "of_a_random_constant_of_an_instance",
            "J == INSTANCE Picks WITH n <- 100000\nI == INSTANCE Picks WITH n <- J!Pick\n\
             D == I!Pick\nAlso == D <= J!Pick",
        ),
        (
            "of_each_instance",
            "I == INSTANCE Picks WITH n <- 100000\nJ == INSTANCE Picks WITH n <- 100000\n\
             D == I!Pick\nAlso == D # J!Pick",
        ),
        (
            "of_each_instance_with_a_constant_of_the_root",
            "n == 100000\nI == INSTANCE Picks\nJ == INSTANCE Picks\nD == I!Pick\nAlso == D # J!Pick",
        ),
        (
            "of_each_instance_without_a_constant",
            "I == INSTANCE Shared\nJ == INSTANCE Shared\nD == I!Far\nAlso == D # J!Far /\\ D # Far",
        ),
        (
            "of_a_module_extended_twice",
            "I == INSTANCE Users\nD == I!Again\nAlso == D = I!Far",
        ),
        (
            "of_the_state",
            "I == INSTANCE Picks WITH n <- x + 1\nD == 1\nAlso == I!Pick \\in 1..(x + 1) /\\ I!Pick = I!Pick",
        ),
        (
            "with_an_argument",
            "I(n) == INSTANCE Picks\nD == 1\nAlso == \\A i \\in 1..50 : I(i)!Pick \\in 1..i",
        ),
        (
            "of_the_same_name_as_another",
            "Pick == RandomElement(1..100000)\nI == INSTANCE Picks WITH n <- 100000\nD == Pick\n\
             Also == D # I!Pick",
        ),
        (
            "unnamed",
            "n == 100000\nINSTANCE Picks\nD == Twice\nAlso == D = Pick * 2",
        ),
    ] {
        outputs(name, definitions, "");
    }
}

/// Each use of an instance with arguments or in a `LET` has the constants of that use.
#[test]
fn a_random_choice_follows_the_arguments_of_the_instance() {
    for (name, definitions) in [
        (
            "of_each_argument",
            "I(n) == INSTANCE Through WITH S <- {}\nD == 1\n\
             Also == \\A k \\in 1..3 : I(k)!Pick = k /\\ I(k)!Chain[2] = k",
        ),
        (
            "in_a_let",
            "D == 1\nAlso == \\A k \\in 1..3 : LET I == INSTANCE Through WITH n <- k, S <- {} IN I!Pick = k",
        ),
        (
            "apart",
            "I(n) == INSTANCE Picks\nJ(n) == INSTANCE Picks\nD == 1\n\
             Also == I(100000)!Pick # J(100000)!Pick",
        ),
        (
            "in_a_let_through_an_unnamed_instance",
            "D == 1\nAlso == \\A k \\in 1..3 : LET I == INSTANCE Around WITH m <- k IN I!Own = k",
        ),
        (
            "apart_through_an_unnamed_instance",
            "I(m) == INSTANCE Around\nJ(m) == INSTANCE Around\nD == 1\nAlso == I(1)!Pick # J(1)!Pick",
        ),
        (
            "of_a_large_set",
            "I == INSTANCE Through WITH n <- 1, S <- [1..14 -> 1..3]\nD == 1\nAlso == I!In",
        ),
        (
            "beside_a_side_effect",
            "I == INSTANCE Through WITH n <- 5, S <- {}\nShow == PrintT(1)\nD == I!Chain[2]\n\
             Also == Chosen[2] = Chosen[0]",
        ),
    ] {
        outputs(name, definitions, "");
    }
}

/// The cfg replaces a constant by the definition: both have the same value.
#[test]
fn a_replaced_constant_has_the_value_of_the_definition() {
    outputs(
        "replaced",
        "CONSTANT c\nF == RandomElement(1..100000)\nD == c\nAlso == c = F",
        "CONSTANT c <- F",
    );
}

/// A constant that the cfg replaces by the level is none, nor is what is chosen with it.
#[test]
fn a_choice_follows_a_replaced_constant_that_changes() {
    for (name, declaration, chosen, replacement) in [
        ("level", "CONSTANT c", "c", "c <- Level"),
        ("operator", "CONSTANT Op(_)", "Op(0)", "Op <- LevelAnd"),
    ] {
        let definitions = format!(
            "{declaration}\nLevel == TLCGet(\"level\")\nLevelAnd(k) == Level + k\n\
             Pick == RandomElement({{{chosen}}})\nD == 1\nAlso == Pick = x + 1"
        );
        outputs(name, &definitions, &format!("CONSTANT {replacement}"));
    }
}

/// A `RECURSIVE` operator without parameters chooses again when it uses itself.
#[test]
fn a_recursive_operator_chooses_until_it_ends() {
    let definitions = "RECURSIVE Until\nUntil == IF RandomElement(1..3) = 1 THEN 1 ELSE Until\n\
                       D == Until\nAlso == TRUE";
    outputs("recursive", definitions, "");
}

/// A function chooses at each point apart from the others: one that has no value does not
/// matter elsewhere, and the function has the same value there however it is reached.
#[test]
fn a_random_function_has_one_value_at_each_point() {
    for (name, definitions) in [
        (
            "without_a_value_at_one",
            "F == [S \\in SUBSET {1, 2, 3} |-> RandomElement(S)]\nD == F[{1, 2, 3}]\n\
             Also == F[{2}] = 2 /\\ D = F[{1, 2, 3}]",
        ),
        (
            "that_applies_itself_without_a_value_at_one",
            "F[i \\in 0..3] == IF i = 0 THEN RandomElement({}) ELSE IF i = 1 THEN \
             RandomElement(1..100000) ELSE F[i - 1] + 1\nD == F[3]\nAlso == D = F[1] + 2",
        ),
        (
            "on_an_infinite_set",
            "F == [n \\in Nat |-> RandomElement(1..100000)]\nG == [F EXCEPT ![0] = 0]\nD == F[7]\n\
             Also == D = G[7] /\\ F[7] # F[8] /\\ G[0] = 0",
        ),
        (
            "whole_and_at_a_point",
            "F == [n \\in 1..5 |-> RandomElement(1..100000)]\nD == F[2]\n\
             Also == [F EXCEPT ![1] = 0][2] = D /\\ \\A n \\in DOMAIN F : [F EXCEPT ![n] = 0][n] = 0",
        ),
        (
            "of_an_instance",
            "I == INSTANCE Shared\nD == I!Chosen[2]\nAlso == I!Chosen[0] = D /\\ [I!Chosen EXCEPT ![0] = 1][1] = D",
        ),
        (
            "of_the_state",
            "I == INSTANCE Base WITH n <- x, S <- {}\nT == INSTANCE Through WITH n <- x, S <- {}\nD == 1\n\
             Also == T!Chain[2] = x /\\ T!Chain[0] = x",
        ),
    ] {
        outputs(name, definitions, "");
    }
}

/// The domain of a random function is read without its points, and a filter is asked for one
/// element without the others.
#[test]
fn a_random_function_or_filter_is_evaluated_only_where_it_is_used() {
    for (name, definitions) in [
        (
            "domain_with_a_point_without_a_value",
            "F == [S \\in SUBSET {1, 2, 3} |-> RandomElement(S)]\nD == F[{2}]\n\
             Also == {} \\in DOMAIN F /\\ Cardinality(DOMAIN F) = 8",
        ),
        (
            "domain_in_its_own_body",
            "F[i \\in 1..4] == IF i + 1 \\in DOMAIN F THEN F[i + 1] ELSE RandomElement(1..100000)\n\
             D == F[1]\nAlso == D = F[4]",
        ),
        (
            "deep_on_an_interval",
            "F[i \\in 0..3000] == IF i = 0 THEN RandomElement(1..100000) ELSE F[i - 1]\n\
             D == F[3000]\nAlso == D = F[0]",
        ),
        (
            "member_of_a_large_filter",
            "F == {s \\in SUBSET (1..60) : Cardinality(s) > RandomElement(0..3)}\nD == 1..5 \\in F\n\
             Also == D /\\ {} \\notin F",
        ),
        (
            "member_of_a_filter",
            "F == {n \\in 1..50 : n > RandomElement(1..50)}\nD == F\n\
             Also == \\A n \\in 1..50 : (n \\in F) = (n \\in {m \\in F : TRUE})",
        ),
        (
            "member_of_an_infinite_filter",
            "F == {n \\in Nat : n > RandomElement(1..50)}\nD == 25 \\in F\n\
             Also == 51 \\in F /\\ 0 \\notin F",
        ),
    ] {
        outputs(name, definitions, "");
    }
}

/// A function that is used as a whole at one of its points is an error and not an endless
/// recursion.
#[test]
fn a_random_function_built_in_its_own_body_is_an_error() {
    let dir = std::env::temp_dir().join("tla_random_constants_whole_in_its_body");
    std::fs::create_dir_all(&dir).unwrap();
    let module = "---- MODULE Spec ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
                  F[i \\in 1..3] == IF i = 1 THEN RandomElement(1..9) ELSE [F EXCEPT ![2] = 0][1]\n\
                  Init == x = F\nNext == x' = x\n====\n";
    std::fs::write(dir.join("Spec.tla"), module).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("Spec.tla")
        .current_dir(&dir)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let text = String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned();
    let expected = "`F` is used as a whole value in its own definition";
    assert_eq!(output.status.code(), Some(75), "{text}");
    assert!(text.contains(expected), "{text}");
}

/// A constant that a `RECURSIVE` operator uses, and that uses it, ends as the choices do.
#[test]
fn a_constant_takes_part_in_a_recursion() {
    for (name, definitions) in [
        (
            "of_definitions",
            "RECURSIVE B\nA == IF RandomElement(1..20) = 1 THEN 1 ELSE B\nB == A\nD == 1\nAlso == A = 1",
        ),
        (
            "of_a_table",
            "RECURSIVE Best(_)\nTable == [k \\in 0..8 |-> IF k = 0 THEN RandomElement(1..100000) \
             ELSE Best(k - 1) + 1]\nBest(k) == Table[k]\nD == Best(8)\nAlso == D = Table[0] + 8",
        ),
    ] {
        outputs(name, definitions, "");
    }
}

/// What a random constant prints is printed once.
#[test]
fn a_random_constant_is_evaluated_once() {
    let definitions =
        "D == IF PrintT(\"chosen\") THEN RandomElement(1..100000) ELSE 0\nAlso == TRUE";
    for text in outputs("prints", definitions, "") {
        assert_eq!(text.matches("\"chosen\"").count(), 1, "{text}");
    }
}
