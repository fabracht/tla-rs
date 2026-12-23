use std::process::Command;

const BEHAVIOR: &str = "INIT Init\nNEXT Next\n";
const OK: i32 = 0;
const VIOLATED: i32 = 12;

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

/// A `LET` operator passed to `Wrap`, or of the operator it calls, does not stand for the
/// module's operator of that name (TLC: 3 and 4 states) (#589, #574).
#[test]
fn a_let_operator_does_not_stand_for_a_passed_operator_of_its_name() {
    let leaves = "EXTENDS Naturals\nVARIABLE x\nA == LET G(z) == TRUE IN G(1)\n\
                  Wrap(F(_)) == A /\\ F(1)\nG(z) == x' = (x + 1) % 3\nInit == x = 0\n\
                  Next == Wrap(G)";
    assert_states("LetInCallee", leaves, &[], BEHAVIOR, 3);
    let captures = "EXTENDS Naturals\nVARIABLES x, y\n\
                    Top(F(_)) == LET H(b) == b + 10 IN H(F(0))\nRECURSIVE H(_)\n\
                    H(n) == IF n = 0 THEN x ELSE H(n - 1)\nInit == x = 0 /\\ y = 10\n\
                    Next == x < 3 /\\ x' = x + 1 /\\ y' = LET f(a) == H(a) IN Top(f)\n\
                    Inv == x = 0 \\/ y = x + 9";
    let cfg = format!("{BEHAVIOR}INVARIANT Inv");
    assert_states("LetInHigherOrder", captures, &[], &cfg, 4);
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

/// `Inv` in the instanced module is its theorem, not the root's invariant (TLC: `Inv`
/// violated) (#398).
#[test]
fn an_instanced_module_reads_its_own_theorem_name() {
    for engine in ["walker", "inference"] {
        let (code, output) = run(
            "TheoremName",
            engine,
            "EXTENDS Naturals, TheoremA\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\n\
             Inv == x < 1 /\\ I!Ok",
            &[
                ("TheoremA", "I == INSTANCE TheoremB"),
                ("TheoremB", "THEOREM Inv == TRUE\nOk == Inv"),
            ],
            &format!("{BEHAVIOR}INVARIANT Inv"),
        );
        assert_eq!(code, Some(VIOLATED), "{engine}\n{output}");
    }
}
