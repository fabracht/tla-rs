use std::path::Path;
use std::process::Command;

fn check(name: &str, expression: &str, engine: &str) -> (Option<i32>, String) {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}_{engine}"));
    std::fs::create_dir_all(&folder).unwrap();
    let spec = folder.join("Bagged.tla");
    let text = format!(
        "---- MODULE Bagged ----\nEXTENDS Integers, Bags, TLC\nVARIABLE x\nInit == x = 0\n\
         Next == UNCHANGED x\nTwo(a, b) == a\nInv == ({expression}) \\in {{}}\n====\n"
    );
    std::fs::write(&spec, text).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .env("TLA_ENGINE", engine)
        .arg(&spec)
        .output()
        .expect("tla runs");
    let text = [output.stdout, output.stderr].concat();
    (
        output.status.code(),
        String::from_utf8_lossy(&text).into_owned(),
    )
}

fn assert_errors(name: &str, expressions: &[&str], message: &str) {
    for (index, expression) in expressions.iter().enumerate() {
        for engine in ["walker", "inference"] {
            let (status, text) = check(&format!("bags_{name}_{index}"), expression, engine);
            assert_eq!(status, Some(75), "{expression}: {text}");
            assert!(text.contains(message), "{expression}: {text}");
        }
    }
}

#[test]
fn an_element_that_cannot_be_compared_with_those_of_a_bag_is_an_error() {
    assert_errors(
        "incomparable",
        &[
            r#"SetToBag({x, 1}) (-) SetToBag({"a"})"#,
            r#"SetToBag({"a"}) (-) SetToBag({x, 1})"#,
            r#"SetToBag({x, 1}) (+) SetToBag({"a"})"#,
            r#"SetToBag({x, 1}) \sqsubseteq SetToBag({"a"})"#,
            r#"BagIn(x, SetToBag({"a"}))"#,
            r#"CopiesIn("a", SetToBag({x, 1}))"#,
            r#"CopiesIn("a", <<4, 2>>)"#,
            r#"CopiesIn(<<x, "a">>, SetToBag({<<x, 1>>}))"#,
            r#"BagUnion({SetToBag({x, 1}), SetToBag({"a"})})"#,
            r#"BagOfAll(LAMBDA v : IF v = "a" THEN 1 ELSE "q", SetToBag({"a", "b"}))"#,
            r#"SetToBag({<<i, 1>> : i \in 1..9}) (+) SetToBag({<<i, "a">> : i \in 1..9})"#,
        ],
        "Attempted to c",
    );
}

/// Among elements built in several ways, also when a set in one of them holds tuples that
/// are not built alike.
#[test]
fn elements_that_cannot_be_compared_are_found_among_others() {
    let unlike = r#"[to |-> {<<1, "a">>, <<2, 2>>}]"#;
    let other = r#"[to |-> {<<1, "a">>, <<2, "b">>}]"#;
    let apart = "[to |-> {<<9, 9>>}, z |-> 1]";
    let functions = "SetToBag({[j \\in {0, i} |-> 1] : i \\in 1..9})";
    assert_errors(
        "among_others",
        &[
            &format!(
                "BagUnion({{SetToBag({{{unlike}}}), SetToBag({{{other}}}), SetToBag({{{apart}}})}})"
            ),
            &format!("SetToBag({{{other}, {apart}}}) @@ SetToBag({{{unlike}, {apart}}})"),
            &format!("SetToBag({{{unlike}, {apart}}}) @@ SetToBag({{{other}, {apart}}})"),
            &format!(
                r#"BagOfAll(LAMBDA i : CASE i = 1 -> {unlike} [] i = 2 -> {other} [] OTHER -> {apart}, SetToBag(1..3))"#
            ),
            &format!(r#"{functions} @@ ([j \in {{0, "a"}} |-> 1] :> 1)"#),
            r#"SetToBag({[n |-> i, v |-> {}] : i \in 1..9}) @@ ([n |-> 1, v |-> 2] :> 1)"#,
        ],
        "Attempted to c",
    );
}

#[test]
fn functions_merge_only_when_the_elements_of_their_domains_can_be_compared() {
    assert_errors(
        "merge",
        &[
            r#"(1 :> 2) @@ ("a" :> 1)"#,
            r#"<<1, 2>> @@ [a |-> 1]"#,
            r#"(<<1, 3>> :> 2) @@ (<<"a", 3>> :> 1)"#,
        ],
        "Attempted to c",
    );
}

#[test]
fn a_count_that_is_no_integer_cannot_be_added_or_compared() {
    assert_errors(
        "no_integer",
        &[
            r#"[a |-> "b"] (+) [a |-> 1]"#,
            r#"[a |-> 1] (+) [b |-> "b"]"#,
            r#"[a |-> "b"] (-) [b |-> 1]"#,
            r#"[a |-> 3] (-) [a |-> "b"]"#,
            r#"[a |-> "b"] \sqsubseteq [a |-> 1]"#,
            r#"BagUnion({[a |-> "b"], [a |-> 1]})"#,
            r#"BagOfAll(LAMBDA v : 0, [a |-> "b", b |-> 1])"#,
            r#"BagCardinality([a |-> "b"])"#,
            r#"SubBag([a |-> "b"])"#,
        ],
        "the count of an element of a bag",
    );
}

#[test]
fn counts_do_not_wrap_around() {
    assert_errors(
        "overflow",
        &[
            "[a |-> 9223372036854775807] (+) [a |-> 1]",
            "BagUnion({[a |-> 9223372036854775807], [a |-> 1]})",
            "BagOfAll(LAMBDA v : 0, [a |-> 9223372036854775807, b |-> 1])",
            "BagCardinality([a |-> 9223372036854775807, b |-> 1])",
            "[a |-> 9223372036854775807] (-) [a |-> -1]",
        ],
        "integer overflow",
    );
}

#[test]
fn an_argument_that_is_no_bag_or_operator_is_an_error() {
    assert_errors("zero", &["SubBag([a |-> 0, b |-> 1])"], "is not a bag");
    assert_errors("arity", &["BagOfAll(Two, SetToBag({1}))"], "Two");
}

/// The exit code and the output of `tla` with `engine` for a specification that passes.
fn check_passing(name: &str, engine: &str) -> (Option<i32>, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .env("TLA_ENGINE", engine)
        .arg(format!("test_cases/should_pass/{name}.tla"))
        .output()
        .expect("tla runs");
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    (output.status.code(), text)
}

/// `Op(e)` for each element, also when the application is primed or `Op` primes a variable,
/// and when an element of one bag is used inside the operator for another.
#[test]
fn an_operator_given_by_name_is_applied_as_a_lambda_is() {
    for engine in ["walker", "inference"] {
        for (name, states) in [("bag_of_all_by_name", 3), ("bag_of_all_nested", 1)] {
            let (code, text) = check_passing(name, engine);
            assert_eq!(code, Some(0), "{name}, {engine}: {text}");
            let found = format!(" {states} distinct states found");
            assert!(text.contains(&found), "{name}, {engine}: {text}");
        }
    }
}
