use std::process::Command;

fn check(spec: &str, engine: &str) -> (Option<i32>, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .env("TLA_ENGINE", engine)
        .arg(format!("test_cases/{spec}.tla"))
        .output()
        .expect("tla runs");
    let printed = [output.stdout, output.stderr].concat();
    (
        output.status.code(),
        String::from_utf8_lossy(&printed).into_owned(),
    )
}

/// `TLCGet("level")` in a fairness action is the level of the state the step leaves
/// (#753), as in TLC: `A` is never enabled in the initial state of the first
/// specification, so its behaviors may stay there.
#[test]
fn a_fairness_action_reads_the_level_of_its_state() {
    for engine in ["walker", "inference"] {
        let (status, printed) = check("should_violate/fairness_level_after", engine);
        assert_eq!(status, Some(13), "{engine}: {printed}");
        let (status, printed) = check("should_pass/fairness_level_before", engine);
        assert_eq!(status, Some(0), "{engine}: {printed}");
    }
}

/// `SelectSeq(s, Op)'` and `SortSeq(s, Op)'` read the next state in the operator that `Op`
/// names (#752), as with a `LAMBDA`.
#[test]
fn a_primed_sequence_operator_applies_a_named_operator_in_the_next_state() {
    for engine in ["walker", "inference"] {
        let (status, printed) = check("should_pass/sequence_operator_primed", engine);
        assert_eq!(status, Some(0), "{engine}: {printed}");
        assert!(printed.contains("3 distinct"), "{engine}: {printed}");
    }
}

/// Both engines explore every combination of the values a step allows, however many there
/// are (#614).
#[test]
fn a_step_with_many_combinations_of_values_is_explored_in_full() {
    for engine in ["walker", "inference"] {
        let (status, printed) = check("should_violate/many_combinations", engine);
        assert_eq!(status, Some(12), "{engine}: {printed}");
        assert!(printed.contains("Inv"), "{engine}: {printed}");
    }
}

/// The inference engine finds the values of `c'` for every value of the next values they are
/// computed from, whichever way the step says how (#614).
#[test]
fn a_next_value_is_found_for_every_one_it_is_computed_from() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("dependent_values");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Plus.tla"),
        "---- MODULE Plus ----\nEXTENDS Integers\nCONSTANT w\nGet == w\n====\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("Net.tla"),
        "---- MODULE Net ----\nEXTENDS Integers\nVARIABLES a, b, c\n\
         Sent(m) == c' = m\nFits(m) == m < 99\nx \\approx y == x = y\n\
         Same(x, y) == x \\approx y\n\
         SetPlus(v) == LET P == INSTANCE Plus WITH w <- v IN c' = P!Get\n====\n",
    )
    .unwrap();
    for (name, step) in [
        ("Operator", "Replaced(Next1)"),
        (
            "OperatorOrValue",
            "(c' = 0 - 1 \\/ Replaced(Next1)) /\\ c' >= 0",
        ),
        ("OperatorInValue", "c' = Added(Next1)"),
        ("OperatorApplied", "Applied(LAMBDA z : z, c')"),
        (
            "NameUsedBefore",
            "((a' + b' < 0 /\\ Sent(0)) \\/ (Fits(a' + b') /\\ Sent(a' + b')))",
        ),
        (
            "InfixOperator",
            "((a' + b' < 0 /\\ c' = 0) \\/ Same(c', a' + b'))",
        ),
        (
            "LetInstance",
            "((a' + b' < 0 /\\ c' = 0) \\/ LET t == a' + b' IN LET P == INSTANCE Plus WITH w <- t IN c' = P!Get)",
        ),
        (
            "InstanceOfParameter",
            "((a' + b' < 0 /\\ c' = 0) \\/ SetPlus(a' + b'))",
        ),
        ("Copy", "c' = a'"),
        ("Equation", "c' = a' + b'"),
        ("Reversed", "a' + b' = c'"),
        ("Call", "Set(c, a' + b')"),
        ("Argument", "c' = Add(a', b')"),
        ("Let", "LET t == a' + b' IN c' = t"),
        ("LetOperator", "LET S(x) == c' = x + b' IN S(a')"),
        ("ParameterAssigned", "Is(c', b')"),
        ("LetNameAssigned", "LET t == c' IN t = a' + b'"),
        ("Condition", "IF a' < 0 THEN c' = 0 ELSE c' = a' + b'"),
        ("Quantifier", "\\E k \\in {a'} : c' = k + b'"),
        ("Case", "CASE a' < 0 -> c' = 0 [] OTHER -> c' = a' + b'"),
        (
            "Filtered",
            "c' = a' + b' /\\ a' + c' > 0 - 1 /\\ ~(c' < a')",
        ),
    ] {
        let text = format!(
            "---- MODULE {name} ----\nEXTENDS Net\n\
             Set(x, y) == x' = y\nAdd(x, y) == x + y\n\
             Is(x, y) == (x = 0 - 1 \\/ x = a' + y) /\\ x >= 0\n\
             Next1(k) == b' + k - 1\nReplaced(F(_)) == c' = a\n\
             Replacement(F(_)) == c' = F(1) + a'\nAdded(F(_)) == F(1) + a'\n\
             Applied(F(_), x) == c' = a\nAppliedTo(F(_), x) == F(x) = a' + b'\nInit == a = 0 /\\ b = 0 /\\ c = 0\n\
             Next == a = 0 /\\ a' \\in 0..20 /\\ b' \\in 0..20 /\\ {step}\n====\n"
        );
        std::fs::write(dir.join(format!("{name}.tla")), text).unwrap();
        std::fs::write(
            dir.join(format!("{name}.cfg")),
            "CONSTANTS Replaced <- Replacement Applied <- AppliedTo\nINIT Init\nNEXT Next\n",
        )
        .unwrap();
        for engine in ["walker", "inference"] {
            let output = Command::new(env!("CARGO_BIN_EXE_tla"))
                .env("TLA_ENGINE", engine)
                .arg(dir.join(format!("{name}.tla")))
                .arg("--allow-deadlock")
                .output()
                .expect("tla runs");
            let printed = String::from_utf8_lossy(&output.stdout);
            assert!(
                printed.contains("441 distinct"),
                "{name} {engine}: {printed}"
            );
        }
    }
}

/// The inference engine finds the values that an operator of an instance gives a variable
/// through its parameter: a primed variable that the operator equates or bounds (#771), or a
/// variable that an operator argument primes (#617).
#[test]
fn an_instance_operator_assigns_through_its_parameter() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("instance_parameters");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Assigns.tla"),
        "---- MODULE Assigns ----\nEXTENDS Integers\nVARIABLE u\n\
         Is(x) == x = u + 1\nIsOneOf(x) == x \\in {u, u + 1}\nCalls(x) == IsOneOf(x)\n\
         Named(x) == LET y == x IN y = u + 1\n====\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("Applies.tla"),
        "---- MODULE Applies ----\nEXTENDS Integers\nAp(F(_), x) == F(x)\n\
         Outer(G(_), y) == Ap(G, y)\nSet(x) == x' = 1\n\
         Both(F(_), G(_), x) == F(x) /\\ G(x)\nSwap(F(_), G(_), x) == Both(G, F, x)\n====\n",
    )
    .unwrap();
    for (name, step) in [
        ("Equal", "I!Is(a')"),
        ("Member", "I!IsOneOf(a')"),
        ("Called", "I!Calls(a')"),
        ("LetName", "I!Named(a')"),
        ("Parameterized", "P(b)!Is(a')"),
        ("ParameterizedCalled", "P(b)!Calls(a')"),
        ("OperatorArgument", "LET w == a IN A!Ap(Set, w)"),
        ("OperatorOfOperator", "LET w == a IN A!Ap(SetToo, w)"),
        ("LambdaArgument", "LET w == a IN A!Ap(LAMBDA x : x' = 1, w)"),
        ("InstanceArgument", "LET w == a IN A!Ap(A!Set, w)"),
        ("Parameter", "Pass(Set, a)"),
        ("PassedOn", "A!Outer(Set, a)"),
        ("PassedOnInLet", "LET w == a IN A!Outer(Set, w)"),
        (
            "LetInstance",
            "LET Z == INSTANCE Applies IN LET w == a IN Z!Ap(Set, w)",
        ),
        (
            "TwoOperators",
            "LET w == a IN A!Ap(Small, w) /\\ A!Ap(Set, w)",
        ),
        (
            "TwoLambdas",
            "LET w == a IN A!Outer(LAMBDA r : r < 3, w) /\\ A!Outer(LAMBDA x : x' = 1, w)",
        ),
        (
            "TwoOperatorsOfLetInstance",
            "LET Z == INSTANCE Applies IN LET w == a IN Z!Outer(Small, w) /\\ Z!Outer(Set, w)",
        ),
        ("Swapped", "LET w == a IN A!Swap(Small, Set, w)"),
        (
            "ParameterizedPassedOn",
            "LET w == a IN Q(b)!Outer(Small, w) /\\ Q(b)!Outer(Set, w)",
        ),
    ] {
        let text = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLES a, b\n\
             I == INSTANCE Assigns WITH u <- b\nP(k) == INSTANCE Assigns WITH u <- k\n\
             A == INSTANCE Applies\nQ(k) == INSTANCE Applies\n\
             Set(x) == x' = 1\nSetToo(x) == Set(x)\nSmall(x) == x < 3\n\
             Pass(F(_), x) == LET w == x IN A!Ap(F, w)\n\
             Init == a = 0 /\\ b = 0\nNext == b' = 1 - b /\\ (a' = 2 \\/ ({step}))\n\
             NotOne == a # 1\n====\n"
        );
        std::fs::write(dir.join(format!("{name}.tla")), text).unwrap();
        std::fs::write(
            dir.join(format!("{name}.cfg")),
            "INIT Init\nNEXT Next\nINVARIANT NotOne\n",
        )
        .unwrap();
        for engine in ["walker", "inference"] {
            let output = Command::new(env!("CARGO_BIN_EXE_tla"))
                .env("TLA_ENGINE", engine)
                .arg(dir.join(format!("{name}.tla")))
                .output()
                .expect("tla runs");
            let printed = String::from_utf8_lossy(&output.stdout);
            assert_eq!(output.status.code(), Some(12), "{name} {engine}: {printed}");
        }
    }
}

/// A step that an instance operator allows through the operator it is given satisfies an action
/// property on both engines (TLC: no error).
#[test]
fn an_action_property_reads_the_next_value_through_an_instance_operator() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("instance_property");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Applies.tla"),
        "---- MODULE Applies ----\nAp(F(_), x) == F(x)\nOuter(G(_), y) == Ap(G, y)\n====\n",
    )
    .unwrap();
    for (name, action) in [
        ("Once", "LET w == a IN A!Ap(Set, w)"),
        ("Twice", "A!Outer(Set, a)"),
        (
            "TwoOperators",
            "LET w == a IN A!Outer(Small, w) /\\ A!Outer(Set, w)",
        ),
        (
            "TwoOperatorsOfLetInstance",
            "LET Z == INSTANCE Applies IN LET w == a IN Z!Ap(Small, w) /\\ Z!Ap(Set, w)",
        ),
    ] {
        let text = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE a\nA == INSTANCE Applies\n\
             Set(x) == x' = 1\nSmall(x) == x < 3\nInit == a = 0\nNext == a' \\in 0..1\n\
             Spec == Init /\\ [][Next]_a\nAllowed == [][a' = 0 \\/ ({action})]_a\n====\n"
        );
        std::fs::write(dir.join(format!("{name}.tla")), text).unwrap();
        std::fs::write(
            dir.join(format!("{name}.cfg")),
            "SPECIFICATION Spec\nPROPERTY Allowed\n",
        )
        .unwrap();
        for engine in ["walker", "inference"] {
            let output = Command::new(env!("CARGO_BIN_EXE_tla"))
                .env("TLA_ENGINE", engine)
                .arg(dir.join(format!("{name}.tla")))
                .output()
                .expect("tla runs");
            let printed = String::from_utf8_lossy(&output.stdout);
            assert_eq!(output.status.code(), Some(0), "{name} {engine}: {printed}");
        }
    }
}

/// The inference engine finds the steps of an operator of another module that primes its
/// parameter through a `LET` operator (#699) or that a parameter of the spec reaches (#613),
/// and passes an operator of an instance to another (#511). The counts are TLC's.
#[test]
fn an_operator_of_another_module_reaches_the_variable_it_primes() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("instance_primes");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Primes.tla"),
        "---- MODULE Primes ----\nEXTENDS Integers\nInc(a) == a' = (a + 1) % 3\n\
         Direct(a) == LET f(u) == u' = (u + 1) % 3 IN f(a)\n\
         Calls(a) == LET f(u) == Inc(u) IN f(a)\n\
         Nested(a) == LET f(u) == LET w == u IN Inc(w) IN f(a)\n\
         Keep(v) == UNCHANGED v\nApply(Op(_), a) == Op(a)\n====\n",
    )
    .unwrap();
    for (name, next, states) in [
        ("LetPrimes", "I!Direct(x)", 3),
        ("LetCalls", "I!Calls(x)", 3),
        ("LetNests", "I!Nested(x)", 3),
        ("Imported", "Nested(x)", 3),
        ("Passed", "Act(x)", 3),
        ("Kept", "x < 2 /\\ (x' = x + 1 \\/ I!Apply(I!Keep, x))", 3),
        ("KeptOnly", "x < 2 /\\ x' = x + 1 /\\ I!Apply(I!Keep, x)", 1),
    ] {
        let text = format!(
            "---- MODULE {name} ----\nEXTENDS Primes\nVARIABLE x\nI == INSTANCE Primes\n\
             Act(w) == I!Inc(w)\nInit == x = 0\nNext == {next}\n====\n"
        );
        std::fs::write(dir.join(format!("{name}.tla")), text).unwrap();
        std::fs::write(
            dir.join(format!("{name}.cfg")),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap();
        for engine in ["walker", "inference"] {
            let output = Command::new(env!("CARGO_BIN_EXE_tla"))
                .env("TLA_ENGINE", engine)
                .arg(dir.join(format!("{name}.tla")))
                .output()
                .expect("tla runs");
            let printed = String::from_utf8_lossy(&output.stdout);
            let expected = format!(" {states} distinct states found");
            assert!(printed.contains(&expected), "{name} {engine}: {printed}");
        }
    }
}

/// An operator that primes its parameter through an instance its module declares, or through a
/// `LET` instance whose `WITH` reads that parameter, takes the variable it is applied to: the
/// step reaches `a = 2` and satisfies the action property on both engines, as in TLC.
#[test]
fn an_operator_primes_through_the_instances_of_its_module() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("instance_in_instance");
    std::fs::create_dir_all(&dir).unwrap();
    for (module, text) in [
        ("Primes", "EXTENDS Integers\nInc(v) == v' = (v + 1) % 3"),
        (
            "Steps",
            "EXTENDS Integers\nVARIABLE w\nStep == w' = (w + 1) % 3\nInc == Step",
        ),
        ("Takes", "CONSTANT F(_)\nIn(x) == F(x)\nDo(x) == In(x)"),
        (
            "Uses",
            "J == INSTANCE Primes\nQ(m) == INSTANCE Primes\nGo(x) == J!Inc(x)\n\
             GoToo(x) == Q(1)!Inc(x)\nInLet(x) == LET Z == INSTANCE Primes IN Z!Inc(x)",
        ),
        (
            "Maps",
            "VARIABLE z\nJ == INSTANCE Steps WITH w <- z\nGo == J!Inc",
        ),
    ] {
        let text = format!("---- MODULE {module} ----\n{text}\n====\n");
        std::fs::write(dir.join(format!("{module}.tla")), text).unwrap();
    }
    for (name, action) in [
        ("Named", "LET w == a IN K(1)!Go(w)"),
        ("Parameterized", "LET w == a IN K(1)!GoToo(w)"),
        ("DeclaredInLet", "LET w == a IN K(1)!InLet(w)"),
        ("Parameter", "Pass(a)"),
        ("WithReadsParameter", "Mapped(a)"),
        (
            "WithReadsLetName",
            "LET x == a IN LET M == INSTANCE Steps WITH w <- x IN M!Inc",
        ),
        ("ParameterizedWith", "MappedToo(a)"),
        ("WithInWith", "MappedTwice(a)"),
        ("OperatorInWith", "Apply(Inc, a)"),
    ] {
        let text = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE a\nK(n) == INSTANCE Uses\n\
             Inc(v) == v' = (v + 1) % 3\nPass(x) == K(2)!Go(x)\n\
             Mapped(x) == LET M == INSTANCE Steps WITH w <- x IN M!Inc\n\
             MappedToo(x) == LET M(n) == INSTANCE Steps WITH w <- x IN M(1)!Inc\n\
             MappedTwice(x) == LET M == INSTANCE Maps WITH z <- x IN M!Go\n\
             Apply(H(_), x) == LET M(n) == INSTANCE Takes WITH F <- H IN M(1)!Do(x)\n\
             Init == a = 0\nNext == a' \\in 0..2 /\\ ({action})\nSmall == a < 2\n\
             Turns == a' = (a + 1) % 3\nAllowed == [][{action}]_a\n====\n"
        );
        std::fs::write(dir.join(format!("{name}.tla")), text).unwrap();
        for (next, checks, code) in [
            ("Next", "INVARIANT Small", 12),
            ("Turns", "PROPERTY Allowed", 0),
        ] {
            let cfg = dir.join(format!("{name}{next}.cfg"));
            std::fs::write(&cfg, format!("INIT Init\nNEXT {next}\n{checks}\n")).unwrap();
            for engine in ["walker", "inference"] {
                let output = Command::new(env!("CARGO_BIN_EXE_tla"))
                    .env("TLA_ENGINE", engine)
                    .arg(dir.join(format!("{name}.tla")))
                    .arg("--config")
                    .arg(&cfg)
                    .output()
                    .expect("tla runs");
                let printed = String::from_utf8_lossy(&output.stdout);
                assert_eq!(
                    output.status.code(),
                    Some(code),
                    "{name} {next} {engine}: {printed}"
                );
            }
        }
    }
}

/// An instance that is used through another one keeps what its `WITH` gives and what it primes:
/// an operator reference in a `WITH`, a parameterized instance whose module declares one, a
/// `LET` instance inside an operator of an instance, an operator passed to it as a `LAMBDA`,
/// a `LET` name of its module that is only primed, an operator in a `WITH` that primes a name
/// around the instance, and an instance of the root with the same name. Each step has the
/// successors TLC finds, on both engines.
#[test]
fn a_nested_instance_keeps_its_with_and_its_primes() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("nested_instance_primes");
    std::fs::create_dir_all(&dir).unwrap();
    for (module, text) in [
        (
            "Steps",
            "EXTENDS Naturals\nVARIABLE w\nStep == w' = (w + 1) % 3",
        ),
        ("Takes", "CONSTANT F(_)\nDo(x) == F(x)"),
        (
            "Reads",
            "EXTENDS Naturals\nVARIABLE z\nLow(e) == e < 3\nJ(n) == INSTANCE Takes WITH F <- Low\n\
             Same == z' = z\nRead == J(1)!Do(z)",
        ),
        (
            "Maps",
            "VARIABLE z\nJ == INSTANCE Steps WITH w <- z\nGo == J!Step",
        ),
        (
            "InLet",
            "T(x) == LET M(n) == INSTANCE Steps WITH w <- x IN M(1)!Step",
        ),
        ("Outer", "K(n) == INSTANCE InLet\nU(x) == K(1)!T(x)"),
        (
            "Passes",
            "Give(H(_), x) == LET M == INSTANCE Takes WITH F <- H IN M!Do(x)\n\
             Keep(x) == Give(LAMBDA q : UNCHANGED q, x)\n\
             Two(x) == Give(LAMBDA q : q' = 2, x)\n\
             Given(x) == LET M == INSTANCE Takes WITH F <- LAMBDA q : x' = q IN M!Do(2)",
        ),
        ("Sets", "EXTENDS Naturals\nVARIABLE w\nSet(e) == w' = e"),
        (
            "SetsInside",
            "EXTENDS Naturals\nVARIABLE z\nS == INSTANCE Sets WITH w <- z\n\
             P(n) == INSTANCE Takes WITH F <- S!Set\nGo == P(1)!Do(2)",
        ),
        ("Other", "EXTENDS Naturals\nStep(x) == x < 5"),
        (
            "Checks",
            "EXTENDS Naturals\nLow(e) == e < 3\nJ == INSTANCE Takes WITH F <- Low\n\
             Both(x) == J!Do(x) /\\ LET M == INSTANCE Steps WITH w <- x IN M!Step",
        ),
        (
            "Primed",
            "EXTENDS Naturals\nVARIABLE z\nTo(v) == LET q == z IN q' = v\nGo(v) == To(v)\n\
             Two == LET q == z IN q' = 2",
        ),
    ] {
        let text = format!("---- MODULE {module} ----\n{text}\n====\n");
        std::fs::write(dir.join(format!("{module}.tla")), text).unwrap();
    }
    for (name, action, code) in [
        ("OperatorInWith", "ReadOf(a)", 12),
        ("DeclaresOne", "Mapped(a)", 12),
        ("LetInOperator", "LET y == a IN K(1)!T(y)", 12),
        ("LetInOperatorOfAnother", "O!U(a)", 12),
        ("OperatorOfParameterized", "BothOf(a)", 12),
        ("LambdaInLet", "TwoOf(a)", 12),
        ("OperatorThatPrimes", "GivenOf(a)", 12),
        ("OperatorThatPrimesInside", "InsideOf(a)", 12),
        ("LambdaThatPrimes", "LET y == a IN Q(1)!Given(y)", 12),
        ("LambdaThatPrimesInLet", "GivenInLet(a)", 12),
        ("SameNameAsARootInstance", "Clash(a)", 12),
        ("SameNameWithArguments", "ClashWith(a)", 12),
        ("LambdaAtTop", "LET y == a IN Q(1)!Two(y)", 12),
        ("UnchangedLambda", "KeepOf(a)", 0),
        ("PrimedByOperator", "ToOf(a)", 12),
        (
            "PrimedOnly",
            "LET y == a IN LET M == INSTANCE Primed WITH z <- y IN M!Two",
            12,
        ),
    ] {
        let text = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE a\n\
             K(n) == INSTANCE InLet\nO == INSTANCE Outer\nQ(n) == INSTANCE Passes\n\
             ReadOf(x) == LET M == INSTANCE Reads WITH z <- x IN M!Read\n\
             Mapped(x) == LET M(n) == INSTANCE Maps WITH z <- x IN M(1)!Go\n\
             TwoOf(x) == LET M(n) == INSTANCE Passes IN M(1)!Two(x)\n\
             KeepOf(x) == LET M(n) == INSTANCE Passes IN M(1)!Keep(x)\n\
             BothOf(x) == LET M(n) == INSTANCE Checks IN M(1)!Both(x)\n\
             J == INSTANCE Other\n\
             Clash(x) == LET M(n) == INSTANCE Maps WITH z <- x IN M(1)!Go\n\
             R(t) == INSTANCE Maps WITH z <- t\nClashWith(x) == R(x)!Go\n\
             GivenOf(x) == LET S == INSTANCE Sets WITH w <- x IN\n\
             \x20 LET P(n) == INSTANCE Takes WITH F <- S!Set IN P(1)!Do(2)\n\
             InsideOf(x) == LET M == INSTANCE SetsInside WITH z <- x IN M!Go\n\
             GivenInLet(x) == LET M(n) == INSTANCE Passes IN M(1)!Given(x)\n\
             ToOf(x) == LET M == INSTANCE Primed WITH z <- x IN M!Go(x + 2)\n\
             Init == a = 0\nNext == a' \\in 0..2 /\\ {action}\nSmall == a < 2\n====\n"
        );
        std::fs::write(dir.join(format!("{name}.tla")), text).unwrap();
        std::fs::write(
            dir.join(format!("{name}.cfg")),
            "INIT Init\nNEXT Next\nINVARIANT Small\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap();
        for engine in ["walker", "inference"] {
            let output = Command::new(env!("CARGO_BIN_EXE_tla"))
                .env("TLA_ENGINE", engine)
                .arg(dir.join(format!("{name}.tla")))
                .output()
                .expect("tla runs");
            let printed = String::from_utf8_lossy(&output.stdout);
            assert_eq!(
                output.status.code(),
                Some(code),
                "{name} {engine}: {printed}"
            );
        }
    }
}

/// An operator of an instance is an operator argument also in a module that is instanced with
/// a parameter, where it is written without arguments (#770): `J!Ap(J!F, 1)` in `Mid`, one of a
/// `LET` instance, and one that assigns a variable. The values and successors are TLC's.
#[test]
fn an_instance_operator_is_an_argument_in_a_module_instanced_with_a_parameter() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("parameterized_arguments");
    std::fs::create_dir_all(&dir).unwrap();
    for (module, text) in [
        (
            "Leaf",
            "CONSTANT k\nF(e) == e + k\nAp(G(_), e) == G(e)\nTo(e) == e' = k",
        ),
        (
            "Mid",
            "CONSTANT c\nJ == INSTANCE Leaf WITH k <- c\nV == J!Ap(J!F, 1)\n\
             W(p) == LET Q == INSTANCE Leaf WITH k <- p IN Q!Ap(Q!F, 1)\n\
             Go(e) == LET h(q) == J!Ap(J!To, q) IN h(e)",
        ),
        (
            "Root",
            "VARIABLE a\nP(n) == INSTANCE Mid WITH c <- n\nInit == a = P(1)!V\n\
             Next == IF a = 2 THEN P(P(1)!W(5))!Go(a) ELSE UNCHANGED a\nSmall == a < 6",
        ),
    ] {
        std::fs::write(
            dir.join(format!("{module}.tla")),
            format!("---- MODULE {module} ----\nEXTENDS Naturals\n{text}\n====\n"),
        )
        .unwrap();
    }
    std::fs::write(
        dir.join("Root.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Small\n",
    )
    .unwrap();
    for engine in ["walker", "inference"] {
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .env("TLA_ENGINE", engine)
            .arg(dir.join("Root.tla"))
            .output()
            .expect("tla runs");
        let printed = String::from_utf8_lossy(&output.stdout);
        assert_eq!(output.status.code(), Some(12), "{engine}: {printed}");
        assert!(printed.contains("a = 6"), "{engine}: {printed}");
    }
}

/// TLC 1.8.0 gives every result here. An instance named in a module is that of the module,
/// whatever instance another module has by its name, an argument that a step only reads is
/// evaluated once, and an operator given to an instance is followed where that passes it on.
#[test]
fn an_instance_is_looked_up_in_the_module_that_names_it() {
    let library = (
        "Lib",
        "CONSTANT k\nF(e) == e + k\nAp(G(_), e) == G(e)\nId(e) == e",
    );
    let values = ("Vals", "CONSTANT m\nF == m + 1");
    let passes = (
        "Passes",
        "CONSTANT k, H(_)\nAp(G(_), e) == G(e)\nInc(e) == Ap(H, e)",
    );
    let steps = (
        "Steps",
        "VARIABLES s, v\nStep == v' = v + 1\nTwice == s = s",
    );
    let sets = ("Sets", "Go(e) == e' = e + 1");
    let reads = ("Reads", "Go(e) == e >= 0");
    for (name, modules, body, code) in [
        (
            "own_values",
            vec![
                library,
                values,
                (
                    "Mid",
                    "CONSTANT c\nJ == INSTANCE Lib WITH k <- c\nP(n) == INSTANCE Vals WITH m <- n\n\
                     V == J!Id(P(3)!F)",
                ),
            ],
            "Q(n) == INSTANCE Mid WITH c <- n\nP(n) == INSTANCE Lib WITH k <- n\n\
             Init == a = Q(1)!V\nNext == a < 6 /\\ a' = P(1)!F(a)\nInv == a < 6",
            12,
        ),
        (
            "own_operator",
            vec![
                library,
                (
                    "Mid",
                    "CONSTANT c\nJ == INSTANCE Lib WITH k <- c\nP(n) == INSTANCE Lib WITH k <- n\n\
                     V == J!Ap(P(3)!F, 1)",
                ),
            ],
            "Q(n) == INSTANCE Mid WITH c <- n\nInit == a = Q(1)!V\n\
             Next == a < 6 /\\ a' = a + 1\nInv == a < 9",
            150,
        ),
        (
            "read_beside_a_prime",
            vec![steps],
            "T(x) == LET M == INSTANCE Steps WITH s <- x, v <- a IN x = x /\\ M!Twice /\\ M!Step\n\
             Bump == IF TLCSet(1, TLCGet(1) + 1) THEN a ELSE a\n\
             Init == a = 0 /\\ TLCSet(1, 0)\nNext == a < 5 /\\ T(Bump)\nInv == TLCGet(1) = a",
            0,
        ),
        (
            "same_name_elsewhere",
            vec![
                sets,
                reads,
                ("Mid", "CONSTANT c\nJ == INSTANCE Sets\nDo(x) == J!Go(x)"),
            ],
            "J == INSTANCE Reads\nR(t) == INSTANCE Mid WITH c <- t\nT(x) == J!Go(x) /\\ x = x\n\
             Init == a = 0\nNext == a < 5 /\\ R(1)!Do(a) /\\ T(RandomElement(1..1000000))\n\
             Inv == a < 5",
            12,
        ),
        (
            "passed_on",
            vec![passes],
            "Act(y) == LET N(m) == INSTANCE Passes WITH k <- m, H <- LAMBDA q : y' = m\n\
             \x20         IN N(2)!Inc(y)\n\
             Init == a = 0\nNext == a = 0 /\\ Act(a)\nInv == a # 2",
            12,
        ),
        (
            "passed_on_inside",
            vec![
                passes,
                (
                    "Mid",
                    "CONSTANT c\nAa(y) == LET Q == INSTANCE Passes WITH k <- c, H <- LAMBDA q : y' = 2\n\
                     \x20        IN Q!Ap(Q!Inc, y)",
                ),
            ],
            "P(m) == INSTANCE Mid WITH c <- m\n\
             Init == a = 0\nNext == a = 0 /\\ P(1)!Aa(a)\nInv == a # 2",
            12,
        ),
    ] {
        let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("names_{name}"));
        std::fs::create_dir_all(&dir).unwrap();
        let root = format!("VARIABLE a\n{body}");
        for (module, text) in modules.into_iter().chain([("Root", root.as_str())]) {
            std::fs::write(
                dir.join(format!("{module}.tla")),
                format!("---- MODULE {module} ----\nEXTENDS Naturals, TLC\n{text}\n====\n"),
            )
            .unwrap();
        }
        std::fs::write(
            dir.join("Root.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap();
        for engine in ["walker", "inference"] {
            let output = Command::new(env!("CARGO_BIN_EXE_tla"))
                .env("TLA_ENGINE", engine)
                .arg(dir.join("Root.tla"))
                .output()
                .expect("tla runs");
            let printed = String::from_utf8_lossy(&output.stdout);
            assert_eq!(
                output.status.code(),
                Some(code),
                "{name} {engine}: {printed}"
            );
        }
    }
}

/// Writes `Lib`, `Root` and `Root.cfg` to a folder of their own and gives the exit code and the
/// output of `tla` on `Root` with each engine.
fn check_root(
    name: &str,
    lib: &str,
    root: &str,
    cfg: &str,
) -> [(&'static str, Option<i32>, String); 2] {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&dir).unwrap();
    for (module, text) in [("Lib", lib), ("Root", root)] {
        std::fs::write(
            dir.join(format!("{module}.tla")),
            format!("---- MODULE {module} ----\nEXTENDS Naturals\n{text}\n====\n"),
        )
        .unwrap();
    }
    std::fs::write(
        dir.join("Root.cfg"),
        format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}"),
    )
    .unwrap();
    ["walker", "inference"].map(|engine| {
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .env("TLA_ENGINE", engine)
            .arg(dir.join("Root.tla"))
            .output()
            .expect("tla runs");
        let printed = [output.stdout, output.stderr].concat();
        (
            engine,
            output.status.code(),
            String::from_utf8_lossy(&printed).into_owned(),
        )
    })
}

/// `Init` gives a variable every value it can have where one of them is that of a variable
/// declared later, whichever way it is written (#776). The numbers of states are TLC's.
#[test]
fn an_initial_value_waits_for_the_variable_it_reads() {
    let lib = "VARIABLE u\nIs(x) == x = u\nIn(x) == x \\in {u, 7}\nAp(F(_), x) == F(x)\n\
               If(x) == IF u = 0 THEN x = u ELSE x = 4";
    for (index, (init, states)) in [
        ("b \\in 0..1 /\\ (a = 9 \\/ I!Is(a))", 4),
        ("b \\in 0..1 /\\ (a = 9 \\/ P(1)!Is(a))", 4),
        ("b \\in 0..1 /\\ (a = 9 \\/ K(b)!Is(a))", 4),
        ("b \\in 0..1 /\\ (a = 9 \\/ a = b)", 4),
        ("b \\in 0..1 /\\ (a = 9 \\/ Is(a))", 4),
        ("b \\in 0..1 /\\ I!In(a)", 4),
        ("b \\in 0..1 /\\ (a = 9 \\/ I!If(a))", 4),
        ("b \\in 0..1 /\\ (a = 9 \\/ I!Ap(LAMBDA q : q = b, a))", 4),
        ("b \\in 0..1 /\\ (a = 9 \\/ I!Ap(I!Is, a))", 4),
        ("b \\in 0..1 /\\ (a = 9 \\/ Give(I!Is, a))", 4),
        ("b \\in 0..1 /\\ (a = 9 \\/ RecGive(I!Is, a, 2))", 4),
        ("b \\in 0..1 /\\ (a = 9 \\/ LET w == a IN I!Is(w))", 4),
        (
            "b \\in 0..1 /\\ (a = 9 \\/ LET Z == INSTANCE Lib WITH u <- b IN Z!Is(a))",
            4,
        ),
        (
            "b \\in 0..1 /\\ (a = 9 \\/ LET Z(k) == INSTANCE Lib WITH u <- b + k IN Z(1)!Is(a))",
            4,
        ),
        ("b \\in 0..1 /\\ \\E i \\in 0..b : I!Is(a) \\/ a = i + 3", 5),
        ("b \\in 0..1 /\\ \\A i \\in {b} : a = i", 2),
        ("b \\in 0..1 /\\ (b = 0 => a = 1) /\\ (b = 1 => a = 2)", 2),
        ("(a = 1 /\\ b \\in 0..a) \\/ (b = 1 /\\ a \\in 0..b)", 3),
        ("(a = 1 /\\ b = a) \\/ (b = 2 /\\ a = b)", 2),
    ]
    .into_iter()
    .enumerate()
    {
        let root = format!(
            "VARIABLES a, b\nI == INSTANCE Lib WITH u <- b\nP(m) == INSTANCE Lib WITH u <- b\n\
             K(u) == INSTANCE Lib\nIs(x) == x = b\nGive(H(_), x) == H(x)\n\
             RECURSIVE RecGive(_, _, _)\n\
             RecGive(H(_), x, n) == IF n = 0 THEN H(x) ELSE RecGive(H, x, n - 1)\n\
             Init == {init}\nNext == UNCHANGED <<a, b>>"
        );
        for (engine, code, printed) in check_root(&format!("init_reads_{index}"), lib, &root, "") {
            assert_eq!(code, Some(0), "{init} {engine}: {printed}");
            assert!(
                printed.contains(&format!(" {states} distinct")),
                "{init} {engine}: expected {states} states: {printed}"
            );
        }
    }
}

/// A variable that `Init` also restricts to `Nat`, or to a set built from it, keeps a
/// large value that another variable gives it. The numbers of states are TLC's.
#[test]
fn a_large_initial_value_restricted_to_the_naturals_is_kept() {
    for (index, (init, restriction, states)) in [
        (
            "(a \\in {0, 5000} /\\ b = a) \\/ (FALSE /\\ a = b)",
            "b \\in Nat",
            2,
        ),
        ("b \\in {0, 5000} /\\ a = b", "a \\in Nat", 2),
        (
            "b \\in {0, 5000} /\\ (a = b \\/ a = b + 1)",
            "a \\in Nat",
            4,
        ),
        (
            "a \\in {0, 5000} /\\ (a = 0 => b = 1) /\\ (a # 0 => b = a)",
            "b \\in Nat",
            2,
        ),
        (
            "b \\in {0, 5000} /\\ a = [i \\in {1} |-> b]",
            "a \\in [{1} -> Nat]",
            2,
        ),
        ("b \\in {0, 5000} /\\ a = [x |-> b]", "a \\in [x : Nat]", 2),
        ("b \\in {0, 5000} /\\ a = <<b, 1>>", "a \\in Nat \\X {1}", 2),
        (
            "b \\in {0, 5000} /\\ a = b",
            "a \\in {n \\in Nat : n >= 0}",
            2,
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let root = format!(
            "VARIABLES a, b\nInit == ({init}) /\\ {restriction}\nNext == UNCHANGED <<a, b>>"
        );
        let name = format!("init_beyond_{index}");
        for (engine, code, printed) in check_root(&name, "Unused == TRUE", &root, "") {
            assert_eq!(code, Some(0), "{root} {engine}: {printed}");
            assert!(
                printed.contains(&format!(" {states} distinct")),
                "{root} {engine}: expected {states} states: {printed}"
            );
        }
    }
}

/// An `Init` whose values cannot all be inferred is left to the default engine, also when
/// looking for them meets an error, such as `"z" = 1`, in a disjunct that TLC does not reach.
/// The numbers of states are TLC's.
#[test]
fn an_error_on_the_way_to_the_initial_values_is_not_one_of_init() {
    for (index, (init, states)) in [
        ("(a = \"z\" /\\ b = 1) \\/ (a = 1 /\\ b \\in 0..a)", 3),
        ("(a = \"z\" /\\ b = 1) \\/ (a = 1 /\\ b = a + 1)", 2),
        (
            "(a = \"z\" /\\ b = 0) \\/ (a = [n |-> 1] /\\ b \\in 0..a.n)",
            3,
        ),
        (
            "(a = \"z\" /\\ b = 0) \\/ (a = 1 /\\ b \\in [1..2 -> 0..a])",
            5,
        ),
        ("(b = 0 /\\ Up(a, b + 1, 1)) \\/ (a = 0 /\\ b = a)", 2),
        ("(b = 0 /\\ Up(a, b + 1, 2)) \\/ (a = 1 /\\ b = a)", 3),
    ]
    .into_iter()
    .enumerate()
    {
        for variables in ["a, b", "b, a"] {
            let root = format!(
                "VARIABLES {variables}\nRECURSIVE Up(_, _, _)\n\
                 Up(x, y, n) == IF n = 0 THEN x = y ELSE Up(x, y, n - 1) \\/ x = n\n\
                 Init == {init}\nNext == UNCHANGED <<a, b>>"
            );
            let name = format!("init_error_{index}_{}", &variables[..1]);
            for (engine, code, printed) in check_root(&name, "Unused == TRUE", &root, "") {
                assert_eq!(code, Some(0), "{root} {engine}: {printed}");
                assert!(
                    printed.contains(&format!(" {states} distinct")),
                    "{root} {engine}: expected {states} states: {printed}"
                );
            }
        }
    }
}

/// Where `Init` leaves a variable without a value, or fails to compute one, for some values of
/// the others, both engines report an error, as TLC does, and not the states they found.
#[test]
fn an_initial_value_that_cannot_be_found_is_an_error() {
    for (index, (init, expected)) in [
        ("b \\in 0..1 /\\ (b = 1 \\/ a = 1)", "not assigned: a"),
        ("a = 1 \\/ b = 2", "not assigned: b"),
        (
            "b \\in 0..1 /\\ (a = 1 \\/ a = 1 \\div 0)",
            "division by zero",
        ),
        (
            "b \\in 0..1 /\\ (a = 1 \\/ (b = 1 /\\ a = 1 \\div 0))",
            "division by zero",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let root = format!("VARIABLES a, b\nInit == {init}\nNext == UNCHANGED <<a, b>>");
        let name = format!("init_leaves_{index}");
        for (engine, code, printed) in check_root(&name, "Unused == TRUE", &root, "") {
            assert_eq!(code, Some(75), "{init} {engine}: {printed}");
            assert!(printed.contains(expected), "{init} {engine}: {printed}");
        }
    }
}

/// An operator that primes its parameter primes the variable it is applied to by the operator
/// it is passed to, without an instance too (#791). The numbers of states are TLC's.
#[test]
fn an_operator_passed_on_primes_the_variable_it_is_applied_to() {
    for (index, action) in [
        "Give(LAMBDA q : q' = 2, a)",
        "Outer(LAMBDA q : q' = 2, a)",
        "Deep(LAMBDA q : q' \\in {2}, a)",
        "Give(LAMBDA q : Give(LAMBDA r : r' = 2, q), a)",
        "Give(LAMBDA q : UNCHANGED q \\/ q' = 2, a)",
        "\\E i \\in {2} : Give(LAMBDA q : q' = i, a)",
        "LET w == a IN Give(LAMBDA q : IF q = 1 THEN q' = 2 ELSE UNCHANGED q, w)",
    ]
    .into_iter()
    .enumerate()
    {
        let root = |next: &str| {
            format!(
                "VARIABLE a\nGive(H(_), x) == H(x)\nOuter(H(_), x) == Give(H, x)\n\
                 Deep(H(_), x) == Outer(LAMBDA t : H(t), x)\nAct == {action}\nInit == a = 1\n\
                 Next == {next}\nProp == [][Act]_a\nStays == a # 2"
            )
        };
        for (kind, next, cfg, expected) in [
            ("step", "Act", "INVARIANT Stays\n", 12),
            ("checked", "a' \\in 0..2 /\\ Act", "INVARIANT Stays\n", 12),
            ("property", "a = 1 /\\ a' = 2", "PROPERTY Prop\n", 0),
        ] {
            let name = format!("passed_on_{kind}_{index}");
            for (engine, code, printed) in check_root(&name, "Unused == TRUE", &root(next), cfg) {
                assert_eq!(code, Some(expected), "{action} {kind} {engine}: {printed}");
            }
        }
    }
}

/// A step that takes a next value from the empty set has no successor (#807), as in TLC.
#[test]
fn an_empty_set_of_next_values_gives_no_step() {
    let root = "VARIABLE x\nInit == x = 0\nNext == x' \\in {}";
    for (engine, code, printed) in check_root("empty_next", "Unused == TRUE", root, "") {
        assert_eq!(code, Some(0), "{engine}: {printed}");
        let counts = "1 states generated, 1 distinct states found";
        assert!(printed.contains(counts), "{engine}: {printed}");
    }
}
