use std::process::Command;

const BEHAVIOR: &str = "INIT Init\nNEXT Next\n";
const OK: i32 = 0;
const VIOLATED: i32 = 12;
const ACTION_VIOLATED: i32 = 13;

/// The exit code and the output of `tla` with `engine` for the module `name`, whose text
/// is `root` between its header and its end, among the modules `others` of `(name, text)`.
fn run(
    name: &str,
    engine: &str,
    root: &str,
    others: &[(&str, &str)],
    cfg: &str,
) -> (Option<i32>, String) {
    let dir = std::env::temp_dir().join(format!("tla_name_scopes_{name}_{engine}"));
    std::fs::create_dir_all(&dir).unwrap();
    for (module, text) in others.iter().chain(&[(name, root)]) {
        std::fs::write(
            dir.join(format!("{module}.tla")),
            format!("---- MODULE {module} ----\n{text}\n====\n"),
        )
        .unwrap();
    }
    std::fs::write(
        dir.join(format!("{name}.cfg")),
        format!("{cfg}\nCHECK_DEADLOCK FALSE\n"),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(format!("{name}.tla"))
        .env("TLA_ENGINE", engine)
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

fn assert_states(name: &str, root: &str, others: &[(&str, &str)], cfg: &str, states: usize) {
    for engine in ["walker", "inference"] {
        let (code, output) = run(name, engine, root, others, cfg);
        assert_eq!(code, Some(OK), "{name} {engine}\n{output}");
        let found = format!(" {states} distinct states found");
        assert!(output.contains(&found), "{name} {engine}\n{output}");
        assert!(!output.contains('$'), "{name} {engine}\n{output}");
    }
}

/// `y` of the operator `Apply` takes is the one its own module defines, not the `y` that
/// `Apply` binds (TLC: 3 states) (#574).
#[test]
fn an_operator_argument_reads_the_definition_its_module_sees() {
    assert_states(
        "ArgumentGlobal",
        "EXTENDS Naturals, ArgumentApply, ArgumentDefines\nG(z) == y = x\nInit == x = 0\n\
         Next == x' \\in 0..2 /\\ Apply(G)",
        &[
            ("ArgumentApply", "Apply(F(_)) == \\E y \\in {7} : F(1)"),
            ("ArgumentDefines", "VARIABLE x\ny == x"),
        ],
        BEHAVIOR,
        3,
    );
}

/// `g` reads the `y` bound around it, not the `y` that `Apply` binds (TLC: 4 states).
#[test]
fn a_let_operator_argument_reads_the_name_bound_around_it() {
    assert_states(
        "ArgumentLocal",
        "EXTENDS Naturals, LocalApply\nVARIABLE x\nInit == x = 0\n\
         Next == x < 3 /\\ x' = x + 1 /\\ \\E y \\in {1} : LET g(a) == a = y IN Apply(g)",
        &[("LocalApply", "Apply(F(_)) == \\E y \\in {7} : F(1)")],
        BEHAVIOR,
        4,
    );
}

/// A name bound before a definition of the same name is the bound value in `UNCHANGED y`
/// and `y'` (TLC: 7, 3 and 4 states, `Inv` never violated) (#588).
#[test]
fn a_bound_name_is_not_a_later_definition_of_that_name() {
    let unchanged = "EXTENDS Naturals\nVARIABLES x, z\nInit == x = 0 /\\ z = 0\n\
                     Next == z < 2 /\\ z' = z + 1 /\\ x' \\in 0..2 /\\ \\E y \\in {1, 2} : UNCHANGED y\n\
                     y == x";
    assert_states("LaterUnchanged", unchanged, &[], BEHAVIOR, 7);
    let primed = "EXTENDS Naturals\nVARIABLE x\nCall == x' = (x + 1) % 3\nInit == x = 0\n\
                  Next == \\E y \\in {1, 2} : (Call /\\ y' = 2)\ny == x";
    assert_states("LaterPrimed", primed, &[], BEHAVIOR, 3);
    let assigned = "EXTENDS Naturals\nVARIABLES x, z\nInit == x = 0 /\\ z = 0\n\
                    Next == z < 3 /\\ z' = z + 1 /\\ \\E y \\in {1, 2} : y' = 2 /\\ x' = 3 - y\n\
                    y == x\nInv == x # 2";
    let cfg = format!("{BEHAVIOR}INVARIANT Inv");
    assert_states("LaterAssigned", assigned, &[], &cfg, 4);
}

/// The names of a property's quantifier and of a later definition are apart in `WF` and
/// `[]<>` too (TLC: 4 states, no error) (#389).
#[test]
fn a_property_reads_its_own_bound_name() {
    assert_states(
        "PropertyName",
        "EXTENDS Integers\nVARIABLE x\nQ == \\E f \\in {0, 1} : x = f\nInit == x = 0\n\
         Next == /\\ \\E f \\in 0..3 : x = f\n        /\\ x' = (x + 1) % 4\n\
         f == x' = 1\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nLive == []<>Q",
        &[],
        "SPECIFICATION Spec\nPROPERTY Live",
        4,
    );
}

/// The cfg's `Base <- D` names the `D` of the root module, not the parameter `D` of an
/// operator that uses `Base` (TLC: 1 state, no error) (#333).
#[test]
fn an_override_is_not_captured_by_a_parameter() {
    assert_states(
        "OverrideParameter",
        "EXTENDS Naturals, OverrideLib\nVARIABLE x\nD == 2\nInit == x = F(10)\n\
         Next == UNCHANGED x\nInv == x = 12",
        &[(
            "OverrideLib",
            "EXTENDS Naturals\nBase == 1\nF(D) == Base + D",
        )],
        &format!("CONSTANT Base <- D\n{BEHAVIOR}INVARIANT Inv"),
        1,
    );
}

/// The `LET G` of `A` ends with `A`: the `G` after it is the module's (TLC: 3 states)
/// (#589). Default engine only: the inference engine does not end on a recursive action.
#[test]
fn a_let_operator_does_not_leave_its_definition() {
    let root = "EXTENDS Naturals\nVARIABLE x\nA == LET G(z) == z = 1 IN G(1)\nRECURSIVE G(_)\n\
                G(z) == IF z = 0 THEN x' = (x + 1) % 3 ELSE G(z - 1)\nInit == x = 0\n\
                Next == A /\\ G(1)";
    let (code, output) = run("LetEnds", "walker", root, &[], BEHAVIOR);
    assert_eq!(code, Some(OK), "{output}");
    assert!(output.contains(" 3 distinct states found"), "{output}");
}

/// `g(v)` reads the `y` of the call it is written in, not that of the call it is passed
/// to: `x'` is `0 + 3 + 2` (TLC: 2 states, `Inv` holds). Default engine only: the
/// inference engine does not end on a recursive action.
#[test]
fn an_argument_of_a_recursive_action_reads_the_names_of_its_own_call() {
    let root = "EXTENDS Naturals\nVARIABLE x\nRECURSIVE R(_, _)\n\
                R(v, n) == \\E y \\in {n + 1} : LET g(a) == a + y IN\n\
                \x20          IF n = 0 THEN x' = v ELSE R(g(v), n - 1)\n\
                Init == x = 0\nNext == x < 3 /\\ R(0, 2)\nInv == x \\in {0, 5}";
    let cfg = format!("{BEHAVIOR}INVARIANT Inv");
    let (code, output) = run("RecursiveArgument", "walker", root, &[], &cfg);
    assert_eq!(code, Some(OK), "{output}");
    assert!(output.contains(" 2 distinct states found"), "{output}");
}

/// The `v` an instance's operator binds is not the `LET v` around the call (TLC: 3
/// states) (#513).
#[test]
fn an_instance_binds_its_own_name_inside_a_let_of_that_name() {
    assert_states(
        "InstanceLet",
        "EXTENDS Naturals\nVARIABLE x\nI == INSTANCE InstanceOp\nInit == x = 0\n\
         Next == x < 2 /\\ x' = x + 1 /\\ LET v == x + 7 IN v > 0 /\\ I!Op({1})",
        &[("InstanceOp", "Op(S) == \\E v \\in S : UNCHANGED v")],
        BEHAVIOR,
        3,
    );
}

/// The `y` that `g` reads is the one of the `LAMBDA` it is written in, not the `y` of the
/// instance's operator it is passed to (TLC: 4 states), also when that operator is the one
/// that takes the `LAMBDA` (TLC: 5 states) (#574).
#[test]
fn an_operator_passed_to_an_instance_reads_the_names_around_it() {
    let sets = "EXTENDS Naturals\nMap(F(_)) == {F(y) : y \\in {1, 2}}\n\
                Over(F(_), S) == UNION {F(y) : y \\in S}\n\
                Some(F(_)) == \\E y \\in {1, 2} : LET g(a) == a + y IN F(g(0))";
    let start = "EXTENDS Naturals\nVARIABLE x\nK == INSTANCE InstanceSets\nInit == x = 0\n";
    assert_states(
        "InstanceClosure",
        &format!(
            "{start}Next == x < 3 /\\ x' \\in \
             K!Over(LAMBDA y : LET g(a) == a + y IN K!Map(g), {{1, 2}})"
        ),
        &[("InstanceSets", sets)],
        BEHAVIOR,
        4,
    );
    assert_states(
        "InstanceNested",
        &format!("{start}Next == x < 3 /\\ K!Some(LAMBDA q : K!Some(LAMBDA r : x' = q * 10 + r))"),
        &[("InstanceSets", sets)],
        BEHAVIOR,
        5,
    );
}

/// The cfg's `Base <- D` is the `D` of the root module inside a set, a `LET` value, a `LET`
/// operator, a `LAMBDA` and a function that bind a `D` of their own (TLC: 1 state, `Inv`
/// holds) (#333).
#[test]
fn an_override_is_not_captured_by_a_binder() {
    assert_states(
        "OverrideBinder",
        "EXTENDS Naturals, OverrideBinders\nVARIABLE x\nD == 2\nInit == x = 0\n\
         Next == UNCHANGED x\n\
         Inv == InSet({5}) = {7} /\\ InValue = 12 /\\ InOperator(1) = 3 /\\ InLambda = 5 \
         /\\ InFunction(20) = 22",
        &[(
            "OverrideBinders",
            "EXTENDS Naturals\nBase == 1\nInSet(S) == {D + Base : D \\in S}\n\
             InValue == LET D == 10 IN Base + D\n\
             InOperator(z) == LET D(q) == q + Base IN D(z)\n\
             Ap(F(_)) == F(3)\nInLambda == Ap(LAMBDA D : D + Base)\n\
             InFunction(D) == [k \\in {1} |-> D + Base][1]",
        )],
        &format!("CONSTANT Base <- D\n{BEHAVIOR}INVARIANT Inv"),
        1,
    );
}

/// An infix operator or a function of a `LET` in an argument reads the `y` around it, not
/// that of the operator called (TLC: 4 states each). Default engine only: the inference
/// engine does not end on a recursive action.
#[test]
fn an_argument_with_an_infix_or_a_function_of_a_let_reads_the_names_around_it() {
    let start = "EXTENDS Naturals\nVARIABLE x\nSet(v) == \\E y \\in {5} : x' = v\n\
                 Init == x = 0\nRECURSIVE R(_, _)\n";
    let infix = "R(v, n) == \\E y \\in {n + 1} : LET a ++ b == a + b + y IN\n\
                 \x20          IF n = 0 THEN x' = v ELSE R(v ++ 0, n - 1)\n\
                 Next == x < 3 /\\ (R(0, 2) \\/ \\E y \\in {1, 2} : LET a ++ b == a + b * y IN Set(7 ++ 2))\n\
                 Inv == x \\in {0, 5, 9, 11}";
    let function = "R(v, n) == \\E y \\in {n + 1} : LET f[a \\in 0..20] == a + y IN\n\
                    \x20          IF n = 0 THEN x' = v ELSE R(f[v], n - 1)\n\
                    Next == x < 3 /\\ (R(0, 2) \\/ \\E y \\in {1, 2} : LET f[a \\in 0..9] == a + y IN Set(f[2]))\n\
                    Inv == x \\in {0, 3, 4, 5}";
    let cfg = format!("{BEHAVIOR}INVARIANT Inv");
    for (name, text) in [("InfixArgument", infix), ("FunctionArgument", function)] {
        let (code, output) = run(name, "walker", &format!("{start}{text}"), &[], &cfg);
        assert_eq!(code, Some(OK), "{name}\n{output}");
        assert!(
            output.contains(" 4 distinct states found"),
            "{name}\n{output}"
        );
    }
}

/// The names of many `LET` values that read one another are kept apart in a time that does
/// not double with each: `Apply` finds the `y` of the root, so there are 3 states.
#[test]
fn values_that_read_one_another_do_not_slow_the_separation() {
    let chain: String = (0..40)
        .map(|index| {
            let read: Vec<String> = (0..index).map(|earlier| format!("a{earlier}")).collect();
            let value = match read.is_empty() {
                true => "0".to_string(),
                false => read.join(" + "),
            };
            format!("LET a{index} == {value} IN ")
        })
        .collect();
    assert_states(
        "ValueChain",
        &format!(
            "EXTENDS Naturals, ArgumentApply, ArgumentDefines\nG(z) == y = x\nInit == x = 0\n\
             P == {chain}a39 = 0\nQ == {chain}LET g(z) == z + a39 IN g(1) = 1\n\
             Next == x' \\in 0..2 /\\ Apply(G)\nInv == P /\\ Q"
        ),
        &[
            ("ArgumentApply", "Apply(F(_)) == \\E y \\in {7} : F(1)"),
            ("ArgumentDefines", "VARIABLE x\ny == x"),
        ],
        &format!("{BEHAVIOR}INVARIANT Inv"),
        3,
    );
}

/// The action of a step is the `LET` operator by its name as written, though its `y` and
/// `Apply`'s are kept apart (TLC: 3 states).
#[test]
fn a_step_of_a_let_operator_shows_its_written_name() {
    let root = "EXTENDS Naturals, StepApply\nVARIABLE x\nInit == x = 0\n\
                Next == \\/ \\E y \\in {1} : LET Step(k) == x' = x + y IN x < 2 /\\ Apply(Step)\n\
                \x20       \\/ \\E y \\in {9} : LET Step(k) == x' = y IN x = 9 /\\ Step(1)\n\
                Inv == x < 2\nStep(z) == z\ny == x";
    let others = [("StepApply", "Apply(F(_)) == \\E y \\in {7} : F(1)")];
    let cfg = format!("{BEHAVIOR}INVARIANT Inv");
    for engine in ["walker", "inference"] {
        let (code, output) = run("StepLabel", engine, root, &others, &cfg);
        assert_eq!(code, Some(VIOLATED), "{engine}\n{output}");
        assert!(output.contains("  x = 2  (was: 1)"), "{engine}\n{output}");
        assert!(!output.contains('$'), "{engine}\n{output}");
    }
}

/// An error shows a `LET` operator by its name as written, though each call of `Op` gives
/// it another.
#[test]
fn an_error_shows_the_written_name_of_a_let_operator() {
    let root = "EXTENDS Naturals\nVARIABLE x\n\
                Op(F(_)) == \\E y \\in {1, 2} : LET g(a) == a + y IN F(g(0))\nInit == x = 0\n\
                Next == x < 3 /\\ Op(LAMBDA q : Op(LAMBDA r : q' = q /\\ x' = q * 10 + r))";
    let (_, output) = run("ErrorName", "walker", root, &[], BEHAVIOR);
    assert!(!output.contains('$'), "{output}");
}

/// An instance a `LET` declares without `WITH` takes its constant `c` from the `c` bound
/// around the `LET`, so that `c` keeps its name although the spec has another (TLC: 11
/// states), also in an operator passed on (TLC: 5 states), and not from the `c` of the
/// operator it is passed to (TLC: 11 states).
#[test]
fn a_let_instance_reads_the_names_bound_around_it() {
    let module = "EXTENDS Naturals\nCONSTANT c\nVARIABLE x\nVal == c + x\n\
                  Up(F(_)) == \\E y \\in {c} : F(y)";
    let start = "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n";
    assert_states(
        "LetInstance",
        &format!(
            "{start}Next == x < 9 /\\ \\E c \\in {{1, 2}} : LET M == INSTANCE LetModule IN x' = M!Val\n\
             c == 7"
        ),
        &[("LetModule", module)],
        BEHAVIOR,
        11,
    );
    assert_states(
        "LetInstancePassed",
        &format!(
            "{start}Next == x < 9 /\\ \\E c \\in {{1, 2}} : LET g(a) == a + c IN \
             LET M == INSTANCE LetModule IN M!Up(LAMBDA k : x' = g(k) + M!Val)\n\
             R == \\E c \\in {{4}} : LET g(a) == a + c IN g(1) = 1"
        ),
        &[("LetModule", module)],
        BEHAVIOR,
        5,
    );
    assert_states(
        "LetInstanceArgument",
        "EXTENDS Naturals, LetHolder\nVARIABLE x\nInit == x = 0\n\
         Next == x < 9 /\\ \\E c \\in {1, 2} : LET M == INSTANCE LetModule IN \
         LET g(a) == M!Val IN Hold(LAMBDA k : x' = g(k))",
        &[
            ("LetModule", module),
            ("LetHolder", "Hold(F(_)) == \\E c \\in {7} : F(c)"),
        ],
        BEHAVIOR,
        11,
    );
}

/// `F` passed on inside `Wide` reads the `y` of its own call, which the binders of a call
/// made while `Wide` runs do not replace (TLC: 4 states).
#[test]
fn an_operator_passed_on_keeps_its_names_during_the_calls_it_makes() {
    assert_states(
        "NestedCalls",
        "EXTENDS Naturals\nVARIABLE x\nK == INSTANCE NestedLib WITH z <- x\nInit == x = 1\n\
         Next == (LET G(y) == 1 IN K!Act(G, 1))\n\
             \\/ \\E y \\in {x, 1} : x' = LET G(p) == y IN LET H(p) == G(x) IN\n\
                  LET F(p) == 1 IN K!Same(H, F)",
        &[(
            "NestedLib",
            "EXTENDS Naturals\nVARIABLE z\n\
             Same(G(_), F(_)) == IF \\E y \\in {0, 2} : G(y) = F(y) THEN 0 ELSE 3\n\
             Wide(H(_)) == LET y == H(1) IN ((LET G(p) == y IN Same(G, H)) + 2 * H(y)) % 5\n\
             Act(G(_), q) == \\E y \\in {G(q), 1} : z' = Wide(G)",
        )],
        BEHAVIOR,
        4,
    );
}

/// The `WITH` of an instance a `LET` declares reads the parameter of the `LAMBDA`, of the
/// action or of the operator of an instance it is in (TLC: 2 states each) (#495).
#[test]
fn a_let_instance_reads_the_parameter_around_it() {
    let module = (
        "ParamModule",
        "EXTENDS Naturals\nCONSTANT c\nVal(y) == y + c",
    );
    let start = "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n";
    let holder = "EXTENDS Naturals\nVARIABLE z\nHold(F(_)) == F(3)\n\
                  Act(G(_), p) == LET M == INSTANCE ParamModule WITH c <- p IN z' = M!Val(G(1))";
    let cfg = format!("{BEHAVIOR}INVARIANT Inv");
    for (name, text, reached) in [
        (
            "ParamLambda",
            "I == INSTANCE ParamHolder WITH z <- x\n\
             Next == x < 3 /\\ x' = I!Hold(LAMBDA k : LET M == INSTANCE ParamModule WITH c <- k IN M!Val(1))",
            4,
        ),
        (
            "ParamAction",
            "Act(c) == LET M == INSTANCE ParamModule IN x' = M!Val(1)\nNext == x < 3 /\\ Act(2)",
            3,
        ),
        (
            "ParamInstance",
            "I == INSTANCE ParamHolder WITH z <- x\nNext == x < 3 /\\ I!Act(LAMBDA q : q, 2)",
            3,
        ),
    ] {
        assert_states(
            name,
            &format!("{start}{text}\nInv == x \\in {{0, {reached}}}"),
            &[module, ("ParamHolder", holder)],
            &cfg,
            2,
        );
    }
}

/// An argument that uses an instance a `LET` declares, given to an operator that binds the
/// name of the constant of the instance, reads the constant around the call (TLC: 5 states).
#[test]
fn an_argument_with_a_let_instance_reads_the_names_around_the_call() {
    assert_states(
        "ArgumentInstance",
        "EXTENDS Naturals, FiniteSets\nVARIABLE x\nI == INSTANCE ArgumentLib WITH z <- x\n\
         H(q) == Cardinality({y \\in 0..2 : 0 > q})\nc == LET q == x IN H(q)\nInit == x = 0\n\
         Next == LET F(p) == 1 IN I!Pick(F, LET M == INSTANCE ArgumentModule IN\n\
             (M!Val(I!Zero(LAMBDA p : c)) + x) % 5)",
        &[
            (
                "ArgumentLib",
                "EXTENDS Naturals\nVARIABLE z\nZero(F(_)) == LET p == F(F(1)) IN 0\n\
                 Pick(G(_), q) == \\E c \\in {G(q), 1} :\n\
                     z' = LET M == INSTANCE ArgumentModule IN (M!Val(q) + c) % 5",
            ),
            (
                "ArgumentModule",
                "EXTENDS Naturals\nCONSTANT c\nVal(y) == (y + 2 * c) % 5",
            ),
        ],
        BEHAVIOR,
        5,
    );
}

/// A `LET` operator called where an instance a `LET` declares reads the parameter `q`, to
/// which the argument of the call is bound, reads the other `q` around its own `LET`
/// (TLC: 3 states).
#[test]
fn a_let_operator_and_a_let_instance_read_different_names() {
    assert_states(
        "TwoReaders",
        "EXTENDS Naturals\nVARIABLE x\nI == INSTANCE TwoReadersLib WITH z <- x\np == x\n\
         Init == x = 0\nNext == LET G(y) == p + 1 IN I!Act(G, 1)",
        &[
            (
                "TwoReadersLib",
                "EXTENDS Naturals\nVARIABLE z\n\
                 Above(H(_), q) == LET M == INSTANCE TwoReadersModule WITH c <- q IN\n\
                     M!Count(LAMBDA p : H(p))\n\
                 Pick(H(_), q) == LET M == INSTANCE TwoReadersModule WITH c <- q IN M!Val(H(q))\n\
                 Act(G(_), p) == \\E c \\in {G(p)} :\n\
                     z' = Pick(LAMBDA y : LET F(q) == y IN Above(F, p), (c + 3 * c) % 5)",
            ),
            (
                "TwoReadersModule",
                "EXTENDS Naturals, FiniteSets\nCONSTANT c\nVal(y) == (y + 2 * c) % 5\n\
                 Count(F(_)) == Cardinality({y \\in 0..2 : F(y) > c})",
            ),
        ],
        BEHAVIOR,
        3,
    );
}

const VALUED: &str = "EXTENDS Naturals\nCONSTANT c\nVal(p) == p + 10 * c\nOne(g) == g + c";

/// [`assert_states`] for a spec with the variable `x`, 0 at first, and the invariant `Inv`.
fn assert_value(name: &str, root: &str, others: &[(&str, &str)], states: usize) {
    let cfg = format!("{BEHAVIOR}INVARIANT Inv");
    let root = format!("EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n{root}");
    assert_states(name, &root, others, &cfg, states);
}

/// The instance `R(1)` of the action reads the `n` of its `\E` for `Range`'s `n`, whose
/// name the operators of `Range` keep (TLC: 3 states).
#[test]
fn a_let_instance_with_parameters_reads_the_name_bound_around_it() {
    assert_value(
        "ParameterizedLetInstance",
        "Total(k) == LET R(d) == INSTANCE ParameterizedRange WITH n <- d + k IN R(1)!Sum\n\
         Next == x < 9 /\\ \\E n \\in {1, 2} :\n\
           LET R(d) == INSTANCE ParameterizedRange WITH n <- n + d IN x' = R(1)!Sum\n\
         n == 5\nInv == x \\in {0, 6, 12}",
        &[(
            "ParameterizedRange",
            "EXTENDS Naturals\nCONSTANT n\nSum == n * (n + 1)",
        )],
        3,
    );
}

/// `Limit` is the `n + 1` of the variable `n` in the instance `M` of `Ok` too, not that of
/// `Ok`'s parameter `n` (TLC: 4 states, `Inv` never violated).
#[test]
fn a_let_instance_keeps_the_state_expression_its_module_is_instanced_with() {
    assert_states(
        "StateLimit",
        "EXTENDS Naturals\nVARIABLE n\nC == INSTANCE StateClock WITH Limit <- n + 1\n\
         Init == n = 0\nNext == n < 3 /\\ n' = n + 1\nInv == C!Ok(2) => n >= 2",
        &[
            (
                "StateClock",
                "EXTENDS Naturals\nCONSTANT Limit\n\
                 Ok(n) == LET M == INSTANCE StateBelow WITH Max <- Limit IN M!Below(n)",
            ),
            (
                "StateBelow",
                "EXTENDS Naturals\nCONSTANT Max\nBelow(v) == v < Max",
            ),
        ],
        &format!("{BEHAVIOR}INVARIANT Inv"),
        4,
    );
}

/// The same with a set map whose variable is the state variable of the `WITH`, and the
/// implicit substitution of `c` (TLC: 1 state, `I!T(5)` is `{35}`).
#[test]
fn a_let_instance_inside_a_binder_keeps_the_state_expression_of_its_module() {
    assert_value(
        "StateImplicit",
        "Next == UNCHANGED x\nI == INSTANCE StateMap WITH c <- x + 3\nInv == I!T(5) = {35}",
        &[
            (
                "StateMap",
                "EXTENDS Naturals\nCONSTANT c\n\
                 T(a) == {LET M == INSTANCE StateValue IN M!Val(x) : x \\in {a}}",
            ),
            ("StateValue", VALUED),
        ],
        1,
    );
}

/// The instance `N` that the module of `M` declares in a `LET` reads the `c` of `M`, the
/// parameter `c` of the operator that declares `M` (TLC: 1 state, `C(1)` is 1).
#[test]
fn a_let_instance_of_a_module_with_a_let_instance_reads_a_parameter() {
    assert_value(
        "NestedLetInstance",
        "Next == UNCHANGED x\nC(c) == LET M == INSTANCE NestedOuter IN M!Par\n\
         D(S) == \\E c \\in S : LET M == INSTANCE NestedOuter IN M!Par = 1\nc == 7\n\
         Inv == C(1) = 1 /\\ D({1}) /\\ ~D({2})",
        &[
            (
                "NestedOuter",
                "CONSTANT c\nPar == LET N(h) == INSTANCE NestedInner WITH e <- c IN N(1)!W",
            ),
            ("NestedInner", "CONSTANT e\nW == e"),
        ],
        1,
    );
}

/// An instance in the `WITH` of another reads the variable `x` and the definition `g`, not
/// the parameters of the operators that use the constant (TLC: 1 state, the values are 25,
/// 23 and 24).
#[test]
fn a_let_instance_in_a_with_reads_the_names_around_it() {
    let inner = |with: &str| format!("(LET N == INSTANCE WithValue WITH c <- {with} IN N!Val(2))");
    let outer = |with: &str| format!("LET M == INSTANCE WithValue WITH c <- {}", inner(with));
    let root = format!(
        "Next == UNCHANGED x\nE == {} IN M!One(3)\nF == {} IN M!Bound\n\
         G(q) == {} IN M!One(q)\nInv == E = 25 /\\ F = {{23}} /\\ G(2) = 24",
        outer("g"),
        outer("x + 2"),
        outer("q"),
    );
    assert_states(
        "WithInWith",
        &format!("EXTENDS Naturals, WithDefines\nVARIABLE x\nInit == x = 0\n{root}"),
        &[
            ("WithDefines", "g == 2"),
            (
                "WithValue",
                &format!("{VALUED}\nBound == {{x + c : x \\in {{1}}}}"),
            ),
        ],
        &format!("{BEHAVIOR}INVARIANT Inv"),
        1,
    );
}

/// The parameter `q` of `Ha` is what its instance reads, not the `q` that the module
/// defines after it, when the module is instanced too (TLC: 1 state, the values are 1 and
/// 11) (#722).
#[test]
fn a_let_instance_reads_a_parameter_and_not_a_later_definition() {
    assert_value(
        "LaterInstance",
        "Next == UNCHANGED x\nI == INSTANCE LaterDefines\nInv == I!Ha(0) = 1 /\\ I!Ha(1) = 11",
        &[
            (
                "LaterDefines",
                "EXTENDS Naturals\n\
                 Ha(q) == LET M == INSTANCE LaterValue WITH c <- q IN M!Val(1)\nq == 2",
            ),
            ("LaterValue", VALUED),
        ],
        1,
    );
}

/// The error of an unbounded `CHOOSE` shows its variable as written, also when a later
/// definition has the name.
#[test]
fn an_unbounded_choose_is_reported_with_the_name_written() {
    let root = "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
                Next == x' = CHOOSE y : y > x\ny == 3";
    for engine in ["walker", "inference"] {
        let (code, output) = run("ChooseName", engine, root, &[], BEHAVIOR);
        assert_ne!(code, Some(OK), "{engine}\n{output}");
        assert!(output.contains("CHOOSE y : "), "{engine}\n{output}");
        assert!(!output.contains('$'), "{engine}\n{output}");
    }
}

/// The instance of a `LAMBDA` reads the parameter `y` of the `LAMBDA`, which is passed to an
/// operator inside an action (TLC: 5 states).
#[test]
fn a_let_instance_in_a_lambda_reads_its_parameter_in_an_action() {
    assert_states(
        "LambdaInstance",
        "EXTENDS Naturals\nVARIABLE x\nBb(p(_)) == p(x)\n\
         Ba(p) == x' = Bb(LAMBDA y : (LET M == INSTANCE LambdaValue WITH c <- y IN M!Val(y)) % 5)\n\
         Init == x \\in {0, 3}\nNext == Ba(x)",
        &[(
            "LambdaValue",
            "EXTENDS Naturals\nCONSTANT c\nVal(p) == (p + 2 * c) % 5",
        )],
        BEHAVIOR,
        5,
    );
}

/// The instance of a `LAMBDA` that is passed to an operator of the same module reads the `q`
/// bound around the call, not the `q` that the root defines (TLC: 4 states).
#[test]
fn a_let_instance_in_a_passed_lambda_reads_the_name_bound_around_the_call() {
    assert_states(
        "PassedLambda",
        "EXTENDS Naturals\nVARIABLE x\nI == INSTANCE PassedCaller WITH z <- x\n\
         Init == x = 0\nNext == I!Pc(1)\nq == 5",
        &[
            (
                "PassedCaller",
                "EXTENDS Naturals\nVARIABLE z\nPa(f, g(_)) == g(f)\n\
                 Pc(f) == \\E q \\in 0..2 :\n\
                   z' = Pa(1, LAMBDA k : LET M == INSTANCE PassedValue WITH c <- q IN M!Val(f))",
            ),
            (
                "PassedValue",
                "EXTENDS Naturals\nCONSTANT c\nVal(p) == p + 2 * c",
            ),
        ],
        BEHAVIOR,
        4,
    );
}

/// Each operator of the instanced module declares an instance that takes the operators of
/// that module for names its own module leaves open, so each instance names the other
/// (TLC: 3 states).
#[test]
fn two_let_instances_that_name_each_other_are_copied_once() {
    assert_states(
        "NamingEachOther",
        "EXTENDS Naturals\nVARIABLE x\n\
         a (+) b == LET M == INSTANCE NamedOuter WITH z <- a, c <- b IN M!Rd(b)\n\
         Init == x = 0\nNext == \\E p, q \\in 0..1 : x < 2 /\\ p (+) q = 7 /\\ x' = x + 1",
        &[
            (
                "NamedOuter",
                "EXTENDS Naturals\nVARIABLE z\nCONSTANT c\n\
                 Rd(q) == LET N(h) == INSTANCE NamedInner WITH e <- h + c + z IN N(q)!W(q)",
            ),
            (
                "NamedInner",
                "EXTENDS Naturals\nCONSTANT e\nW(q) == LET h == q IN h + 2 * e",
            ),
        ],
        BEHAVIOR,
        3,
    );
}

/// The instance `N` that the module of `M` declares reads the `q` of the call of `Aa` that
/// uses it, through the `WITH` expression of `M`, also when the argument of that call is
/// another call of `Aa` (TLC: 2 states).
#[test]
fn a_nested_instance_reads_the_parameter_of_its_own_call() {
    assert_value(
        "NestedReadsItsCall",
        "Aa(q) == LET M(p) == INSTANCE CallOuter WITH c <- p + q IN M(q)!Val(q)\n\
         V == LET g(y) == Aa(y) IN Aa(g(1))\n\
         Next == x = 0 /\\ x' = V\nInv == x \\in {0, 49}",
        &[
            (
                "CallOuter",
                "EXTENDS Naturals\nCONSTANT c\n\
                 Val(p) == LET N(h) == INSTANCE CallInner WITH e <- h + c IN N(p)!W(c)",
            ),
            (
                "CallInner",
                "EXTENDS Naturals\nCONSTANT e\nW(c) == e + 2 * c",
            ),
        ],
        2,
    );
}

/// The outer of two calls of the same `LAMBDA`, whose instance reads `y`, still has its `y`
/// after the inner one, which its argument makes, is done (TLC: 4 states).
#[test]
fn a_call_inside_another_leaves_what_the_instance_of_the_outer_one_reads() {
    assert_states(
        "CallInsideAnother",
        "EXTENDS Naturals, SelfApplier\n\
         I == INSTANCE SumOfCalls WITH z <- x, c <- (x + 2 * x) % 5\n\
         Init == x \\in {0, 3}\n\
         V == Bb(LAMBDA y : LET M == INSTANCE MapTwice WITH c <- [k \\in 0..4 |-> x][y]\n\
                             IN M!Map(I!Pb, [p \\in 0..4 |-> y][x]))\n\
         Next == x < 9 /\\ x' = 9 + V",
        &[
            (
                "SelfApplier",
                "EXTENDS Naturals\n\
         VARIABLE x\n\
         Bb(g(_)) == LET q[y \\in 0..4] == g([p \\in 0..4 |-> y][y]) IN q[g(g(1))]",
            ),
            (
                "SumOfCalls",
                "EXTENDS Naturals, FiniteSets\n\
         VARIABLES z, c\n\
         Pa(p(_)) == LET k[q \\in 0..4] == CHOOSE g \\in 0..4 : g = Cardinality({y \\in 0..3 : q = z}) IN k[p(z)]\n\
         Pb(f) == Pa(LAMBDA g : (Pa(LAMBDA y : g) + (LET q[p \\in 0..4] == p IN q[c])) % 5)",
            ),
            (
                "MapTwice",
                "EXTENDS Naturals\n\
         CONSTANT c\n\
         Map(f(_), q) == LET y == f(q) IN f((y + c) % 5)",
            ),
        ],
        BEHAVIOR,
        4,
    );
}

const SUM: (&str, &str) = (
    "PlusConstant",
    "EXTENDS Naturals\nCONSTANT c\nVal(p) == p + c",
);

/// The `WITH` expression of `M` calls the operator that `g` takes, also when another module
/// has an operator of that name (TLC: 7).
#[test]
fn a_let_instance_calls_the_operator_parameter_it_reads() {
    assert_value(
        "ReadsOperatorOfModule",
        "k(n) == 100\nLOCAL INSTANCE CallsWithOperator\n\
         V == g(LAMBDA n : n + x, 5)\nNext == x = 0 /\\ x' = V\nInv == x \\in {0, 7}",
        &[
            SUM,
            (
                "CallsWithOperator",
                "EXTENDS Naturals\nAa(p, f(_)) == f(p)\n\
                 g(k(_), y) == LET M == INSTANCE PlusConstant WITH c <- Aa(2, k) IN M!Val(y)",
            ),
        ],
        2,
    );
}

/// The same for a parameter called in the `WITH` expression itself, given the name of an
/// operator (TLC: 9).
#[test]
fn a_let_instance_calls_a_named_operator_argument() {
    assert_value(
        "ReadsNamedOperator",
        "G(q(_)) == LET M == INSTANCE PlusConstant WITH c <- q(4) IN M!Val(1)\n\
         Dbl(n) == 2 * n\nV == G(Dbl)\nNext == x = 0 /\\ x' = V\nInv == x \\in {0, 9}",
        &[SUM],
        2,
    );
}

/// The same for an operator of an instance (TLC: 4).
#[test]
fn a_let_instance_calls_an_operator_argument_of_an_instance() {
    assert_value(
        "ReadsInstanceOperator",
        "I == INSTANCE TwiceAndOne\n\
         H(g(_)) == LET M == INSTANCE PlusConstant WITH c <- g(x) IN M!Val(3)\n\
         V == H(I!Tw)\nNext == x = 0 /\\ x' = V\nInv == x \\in {0, 4}",
        &[SUM, ("TwiceAndOne", "EXTENDS Naturals\nTw(n) == 2 * n + 1")],
        2,
    );
}

/// The `p` in the `WITH` expression of `N` is the parameter of the instance `M`, not that of
/// the operator `Val` which reads the constant (TLC: 11).
#[test]
fn a_nested_instance_reads_the_parameter_of_the_instance_around_it() {
    assert_value(
        "ReadsInstanceParameter",
        "G(q) == LET M(p) == INSTANCE PlusConstant WITH\n\
                   c <- LET N == INSTANCE PlusConstant WITH c <- p IN N!Val(q)\n\
                 IN M(10)!Val(1)\n\
         V == G(x)\nNext == x = 0 /\\ x' = V\nInv == x \\in {0, 11}",
        &[SUM],
        2,
    );
}

/// The function that `Pa` applies is evaluated with the operator that `Pa` takes (TLC: 89).
#[test]
fn a_function_body_calls_the_operator_that_a_let_instance_can_read() {
    assert_value(
        "FunctionCallsOperator",
        "I == INSTANCE AppliesTwice WITH c <- 2\nAa(y) == y + 1\n\
         V == I!Pb(1, Aa)\nNext == x = 0 /\\ x' = V\nInv == x \\in {0, 89}",
        &[
            SUM,
            (
                "AppliesTwice",
                "EXTENDS Naturals\nCONSTANT c\n\
                 Pa(f(_), p) ==\n\
                   LET g == f(LET M(k) == INSTANCE PlusConstant WITH c <- k + p IN M(p)!Val(p))\n\
                   IN f([q \\in 0..4 |-> g][c])\n\
                 Pb(y, q(_)) == Pa(LAMBDA g : Pa(q, g), 3)",
            ),
        ],
        2,
    );
}

/// An argument that uses a `LET` instance is still primed where the operator called primes
/// its parameter: directly, through a `LET` operator that binds it, or through an operator
/// it is passed with (TLC: 4 states each).
#[test]
fn an_argument_that_uses_a_let_instance_can_be_primed() {
    let argument = "(LET M == INSTANCE PlusConstant WITH c <- x IN M!Val(x))";
    let calls = [
        ("PrimedByInstance", format!("I!Chk({argument})")),
        (
            "PrimedByLetOperator",
            format!("LET F(p) == p >= 0 /\\ I!Chk(p) IN F({argument})"),
        ),
        (
            "PrimedByOperatorArgument",
            format!("I!Twice(LAMBDA p : I!Chk(p), {argument})"),
        ),
        (
            "PrimedAndRead",
            format!(
                "LET y == {argument} IN I!Chk(y) /\\ \
                 (LET N == INSTANCE PlusConstant WITH c <- y IN N!Val(0)) = x + x"
            ),
        ),
    ];
    for (name, call) in calls {
        assert_states(
            name,
            &format!(
                "EXTENDS Naturals\nVARIABLE x\nI == INSTANCE PrimesParameter\nInit == x = 0\n\
                 Next == x < 3 /\\ x' = x + 1 /\\ {call}"
            ),
            &[
                SUM,
                (
                    "PrimesParameter",
                    "EXTENDS Naturals\nChk(v) == v' = v + 2\nTwice(f(_), w) == f(w) /\\ f(w)",
                ),
            ],
            BEHAVIOR,
            4,
        );
    }
}

/// Calls inside one another do not double the text of the `LAMBDA`s they take, which 40 of
/// them would never finish (TLC: 43).
#[test]
fn nested_operator_arguments_are_not_copied() {
    let nested = (0..40).fold("LAMBDA g : g".to_string(), |inner, level| {
        format!("LAMBDA g{level} : Pa({inner}, g{level})")
    });
    assert_value(
        "NestedOperators",
        &format!(
            "Pa(f(_), p) == f(LET M == INSTANCE PlusConstant WITH c <- 1 IN M!Val(p))\n\
             V == Pa({nested}, 2)\nNext == x = 0 /\\ x' = V\nInv == x \\in {{0, 43}}"
        ),
        &[SUM],
        2,
    );
}

const LEAF: (&str, &str) = (
    "PathLeaf",
    "EXTENDS Naturals\nCONSTANT c\nVal(k) == k + c\nHp(F(_)) == LET d == 1 IN d + F(1)",
);

/// The operator of an instance named inside the module of a `LET` instance, `J!N!Val` or
/// `J!P(d)!Val`, reads the parameter `b` that the `WITH` of `J` reads, and not the `b` defined
/// later (TLC: `Inv` holds, and is violated with the bound 10).
#[test]
fn a_path_through_a_let_instance_reads_the_parameter_around_it() {
    let mid = (
        "PathMid",
        "EXTENDS Naturals\nCONSTANT c\nN == INSTANCE PathLeaf WITH c <- c\n\
         P(e) == INSTANCE PathLeaf WITH c <- c + e",
    );
    let root = |inv: &str| {
        format!(
            "EXTENDS Naturals\nVARIABLE x\n\
             G(b) == LET J == INSTANCE PathMid WITH c <- b IN J!N!Val(b)\n\
             H(b) == LET J == INSTANCE PathMid WITH c <- b IN J!P(b)!Val(b)\nb == 0\n\
             Init == x = 0\nNext == x < 6 /\\ x' = x + 1\nInv == {inv}"
        )
    };
    let cfg = format!("{BEHAVIOR}INVARIANT Inv");
    let others = [mid, LEAF];
    let holds = root("G(x) = 2 * x /\\ H(x) = 3 * x");
    assert_states("PathValue", &holds, &others, &cfg, 7);
    for engine in ["walker", "inference"] {
        let (code, output) = run("PathBound", engine, &root("G(x) < 10"), &others, &cfg);
        assert_eq!(code, Some(VIOLATED), "{engine}\n{output}");
    }
}

/// An instance of a `LET` in a module nested in the root (TLC: 4 states).
#[test]
fn a_let_instance_in_a_nested_module_is_found() {
    assert_states(
        "NestedLet",
        "EXTENDS Naturals\nVARIABLE x\n---- MODULE P ----\nEXTENDS Naturals\nCONSTANT c\n\
         Val(k) == k + c\n====\n---- MODULE A ----\nEXTENDS Naturals\nTw(F(_)) == F(F(1))\n\
         Op(v) == Tw(LAMBDA e : LET M == INSTANCE P WITH c <- v IN M!Val(e))\n====\n\
         I == INSTANCE A\nInit == x = 0\nNext == x < 6 /\\ x' = I!Op(x)",
        &[],
        BEHAVIOR,
        4,
    );
}

/// An action of an instance passes a `LAMBDA` that reads the names of its own binders to an
/// instance that its `LET` declares (TLC: 13 states).
#[test]
fn an_instance_passes_an_operator_to_a_let_instance_of_its_action() {
    assert_states(
        "PathStep",
        "EXTENDS Naturals\nVARIABLE x\n---- MODULE A ----\nEXTENDS Naturals\nVARIABLE v\n\
         CONSTANT c\nStep(q) == \\E y \\in {1, 2} :\n\
         \x20 LET J == INSTANCE PathAct WITH w <- v, c <- y + q IN J!Do(LAMBDA z : z + q)\n\
         ====\nI == INSTANCE A WITH v <- x, c <- 1\nInit == x = 0\nNext == x < 12 /\\ I!Step(1)",
        &[(
            "PathAct",
            "EXTENDS Naturals\nVARIABLE w\nCONSTANT c\n\
             Do(F(_)) == \\E y \\in {0, c} : w < 9 /\\ w' = w + F(y)",
        )],
        BEHAVIOR,
        13,
    );
}

/// What a `LET` value costs is not spent where nothing reads it, however many calls are
/// around it (TLC: 3 states).
#[test]
fn an_unread_let_value_beside_a_let_instance_is_not_evaluated() {
    assert_value(
        "UnreadValue",
        "RECURSIVE T(_, _)\n\
         T(n, b) == IF n = 0 THEN LET J == INSTANCE PathLeaf WITH c <- b IN J!Val(1)\n\
         \x20          ELSE LET q == T(n - 1, b) + T(n - 1, b + 1) IN b + 1\n\
         Next == x < 2 /\\ x' = x + 1\nInv == T(40, x) = x + 1",
        &[LEAF],
        3,
    );
}

/// A `LET` value that has none is an error only where it is read, also when an instance that
/// a `LET` declares can read it (TLC: 3 states).
#[test]
fn a_let_instance_that_is_not_used_does_not_need_the_value_it_reads() {
    assert_value(
        "UnusedValue",
        "F(d) == LET b == (LET J == INSTANCE UnusedMid WITH c <- d IN J!G(x)) IN\n\
         \x20       LET e == (LET K == INSTANCE PathLeaf WITH c <- b + x IN K!Val(0)) IN 1\n\
         Next == x < 2 /\\ x' = x + 1\nInv == F({1}) = 1",
        &[
            (
                "UnusedMid",
                "EXTENDS Naturals\nCONSTANT c\nN == INSTANCE PathLeaf WITH c <- c\n\
                 G(d) == N!Hp(N!Val)",
            ),
            LEAF,
        ],
        3,
    );
}

/// A `LET` value of `x'` that a `LET` instance reads waits for the step to assign `x`
/// (TLC: 3 states).
#[test]
fn a_let_instance_reads_a_next_value_assigned_later() {
    assert_states(
        "NextValue",
        "EXTENDS Naturals\nVARIABLE x\n\
         G(b) == x' = x + 1 /\\ LET K == INSTANCE PathLeaf WITH c <- b IN K!Val(0) < 3\n\
         Init == x = 0\nNext == G(x')",
        &[LEAF],
        BEHAVIOR,
        3,
    );
}

/// The cfg's `Base <- D` is not the parameter `D` of an instance (TLC: `Inv` holds).
#[test]
fn an_override_is_not_captured_by_a_parameter_of_an_instance() {
    let root = "EXTENDS Naturals\nVARIABLE x\nBase == 1\n\
                J(D) == INSTANCE PathLeaf WITH c <- D + Base\n\
                G(k) == LET L(D) == INSTANCE PathLeaf WITH c <- D + Base IN L(k)!Val(0)\n\
                Init == x = 1\nNext == x < 3 /\\ x' = x + 1\n\
                Inv == J(x)!Val(0) = x + 7 /\\ G(x) = x + 7\nD == 7";
    let cfg = format!("{BEHAVIOR}INVARIANT Inv\nCONSTANT Base <- D");
    assert_states("OverrideInstance", root, &[LEAF], &cfg, 3);
}

/// The parameter of a temporal operator, and the variable of a quantifier around a temporal
/// formula, are read by an instance that a `LET` inside declares (exit codes from TLC).
#[test]
fn a_property_reads_the_names_that_a_let_instance_reads() {
    let act = (
        "PropertyAct",
        "EXTENDS Naturals\nVARIABLE w\nCONSTANT c\nNxt == w' = w + c\nSp == [][Nxt]_w\n\
         Below == w < c\nReached == <>(w > 2 + c)",
    );
    let read = "LET J == INSTANCE PropertyAct WITH w <- x, c <- k IN";
    let cases = [
        ("R(k)", "J!Sp", "R(1)", OK),
        ("R(k)", "J!Sp", "R(2)", ACTION_VIOLATED),
        ("R(k)", "[][J!Nxt]_x", "R(1)", OK),
        ("R(k)", "[][J!Nxt]_x", "R(2)", ACTION_VIOLATED),
        ("R(k)", "[]J!Below", "R(5)", OK),
        ("R(k)", "[]J!Below", "R(3)", VIOLATED),
        ("R(k)", "J!Reached", "R(1)", OK),
        ("R(k)", "J!Reached", "R(2)", ACTION_VIOLATED),
        ("R(k)", "<>J!Below", "\\A k \\in {1, 5} : R(k)", OK),
        (
            "R(k)",
            "<>[]J!Below",
            "\\A k \\in {1, 5} : R(k)",
            ACTION_VIOLATED,
        ),
    ];
    for (index, (operator, formula, property, expected)) in cases.iter().enumerate() {
        let root = format!(
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 4 /\\ x' = x + 1\n\
             Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n{operator} == {read} {formula}\n\
             Property == {property}"
        );
        for engine in ["walker", "inference"] {
            let (code, output) = run(
                &format!("PropertyRead{index}"),
                engine,
                &root,
                &[act],
                "SPECIFICATION Spec\nPROPERTY Property",
            );
            assert_eq!(code, Some(*expected), "{formula} {property}\n{output}");
        }
    }
}

/// The names an instance of a `LET` reads are followed through an instance nested in it that
/// reads them in its `WITH` (TLC: 3 states).
#[test]
fn a_nested_let_instance_reads_a_parameter_beside_an_operator_parameter() {
    assert_value(
        "NestedRead",
        "G(F(_), b) == LET K(q) == INSTANCE NestedReadMid WITH\n\
         \x20               c <- (LET J == INSTANCE PathLeaf WITH c <- b IN J!Val(1)) IN K(x)!Hq(1)\n\
         Next == x < 2 /\\ x' = x + 1\nInv == G(LAMBDA d : 1, x) = x + 2",
        &[
            (
                "NestedReadMid",
                "EXTENDS Naturals\nCONSTANT c\n\
                 Hq(q) == LET J == INSTANCE PathLeaf WITH c <- c IN J!Val(q)",
            ),
            LEAF,
        ],
        3,
    );
}

/// The `WITH` of a `LET` instance calls an operator parameter that the caller got as a
/// parameter of its own (TLC: 2 states).
#[test]
fn a_let_instance_calls_an_operator_passed_through_two_calls() {
    assert_value(
        "PassedTwice",
        "K(G(_), c) == LET J == INSTANCE PathLeaf WITH c <- G(c) IN J!Val(c)\n\
         Ac(F(_), c) == K(F, c)\nNext == x < 1 /\\ x' = Ac(LAMBDA c : c, 0) + 1\n\
         Inv == Ac(LAMBDA c : c + 1, x) = 2 * x + 1",
        &[LEAF],
        2,
    );
}

/// The value of a `LET` in an action of an instance is an operator without parameters that its
/// module extends, which the `WITH` of a `LET` instance reads (TLC: 2 states).
#[test]
fn a_let_instance_in_an_action_reads_a_definition_its_module_extends() {
    assert_states(
        "ActionDefinition",
        "EXTENDS Naturals\nVARIABLE x\nR == INSTANCE DefinitionMid\nSpec == R!Sp",
        &[
            ("DefinitionLow", "q == 1"),
            (
                "DefinitionMid",
                "EXTENDS Naturals, DefinitionLow\nVARIABLE x\n\
                 Ac(G(_), c) == \\E p \\in {G(c)} : x' = p\n\
                 Nx == LET p == q IN\n\
                 \x20     Ac(LAMBDA c : c, LET J == INSTANCE PathLeaf WITH c <- p IN J!Val(1))\n\
                 Sp == x = 0 /\\ [][Nx]_x",
            ),
            LEAF,
        ],
        "SPECIFICATION Spec",
        2,
    );
}

/// The argument of an instance, which holds a binder or a `LET`, reaches a second instance
/// with parameters through the `WITH` of the first (TLC: 8 states each).
#[test]
fn an_argument_with_a_binder_reaches_the_instance_inside_an_instance() {
    let inner = "EXTENDS Naturals\nCONSTANT d\nV(n) == n + d";
    let middle = "EXTENDS Naturals\nCONSTANT c\nI(b) == INSTANCE ReachedInner WITH d <- b\n\
                  A == I(c)!V(1)";
    let adds_one = "LET M == INSTANCE ReachedInner WITH d <- 1 IN M!V(c)";
    let adds_the_parameter = "LET M == INSTANCE ReachedInner WITH d <- c IN M!V(1)";
    for (name, with, next) in [
        (
            "ReachedFilter",
            adds_one,
            "J(Cardinality({a \\in 0..x : a >= 0}))!A",
        ),
        (
            "ReachedChoose",
            adds_one,
            "J(CHOOSE a \\in {x + 1} : TRUE)!A",
        ),
        (
            "ReachedOperator",
            adds_one,
            "J(LET K(a) == a + 1 IN K(x))!A",
        ),
        ("ReachedValue", adds_one, "J(LET a == x + 1 IN a)!A"),
        (
            "ReachedLambda",
            adds_one,
            "App(LAMBDA a : LET K(b) == b + a IN K(1))",
        ),
        (
            "ReachedParameter",
            adds_the_parameter,
            "J(LET K(a) == a + 1 IN K(x))!A",
        ),
    ] {
        assert_states(
            name,
            &format!(
                "EXTENDS Naturals, FiniteSets\nVARIABLE x\n\
                 J(c) == INSTANCE ReachedMiddle WITH c <- ({with})\nApp(F(_)) == J(F(x))!A\n\
                 Init == x = 1\nNext == x < 20 /\\ x' = {next}"
            ),
            &[("ReachedInner", inner), ("ReachedMiddle", middle)],
            BEHAVIOR,
            8,
        );
    }
}

/// The same through a copy of the outer instance, which reads the `e` of the `LAMBDA` around
/// it: `K(c)` of the middle module gets its argument in place (TLC: 3 states).
#[test]
fn an_argument_reaches_the_instance_inside_a_let_instance() {
    assert_states(
        "CopiedReference",
        "EXTENDS Naturals\nVARIABLE x\nApp(F(_)) == F(x)\nInit == x = 0\n\
         Next == x < 60 /\\ x' = App(LAMBDA e : \
         LET K(q) == INSTANCE CopiedMiddle WITH c <- x + e IN K(e)!Ho(1))",
        &[
            (
                "CopiedInner",
                "EXTENDS Naturals\nCONSTANT c\nVal(d) == d + 10 * c",
            ),
            (
                "CopiedMiddle",
                "EXTENDS Naturals\nCONSTANT c\n\
                 Hq(b) == LET K(e) == INSTANCE CopiedInner WITH c <- b + c IN K(c)!Val(1)\n\
                 Ho(b) == LET q == Hq(b) IN q + 1",
            ),
        ],
        BEHAVIOR,
        3,
    );
}

/// The operand of a selector that has no value here is shown as the module writes it.
#[test]
fn a_selector_error_shows_the_names_written() {
    for engine in ["walker", "inference"] {
        let (_, output) = run(
            "SelectorNames",
            engine,
            "EXTENDS Naturals\nVARIABLE x\nG(a) == LET b == a + 1 IN b * 2\nInit == x = 0\n\
             Next == x' = x\nInv == \\A a \\in {x} : G(a)!:!b = 1\nb == 40",
            &[],
            "INIT Init\nNEXT Next\nINVARIANT Inv",
        );
        assert!(
            output.contains("got LET b == a + 1 IN b * 2\n"),
            "{engine}\n{output}"
        );
        assert!(!output.contains('$'), "{engine}\n{output}");
    }
}
