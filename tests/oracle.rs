use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::sync::Arc;

use tla_checker::ast::{Env, Value};
use tla_checker::checker::{CheckResult, CheckerConfig, PrepareSpecError, check};
use tla_checker::config::{apply_config, override_operators, parse_cfg};
use tla_checker::parser::parse;

/// The suite runs under the walker by default; `TLA_ENGINE=inference` runs the
/// whole suite under the legacy engine so both can be exercised in CI.
fn inference_engine_selected() -> bool {
    std::env::var("TLA_ENGINE").ok().as_deref() == Some("inference")
}

fn check_spec_file(path: &Path) -> CheckResult {
    check_spec_file_with_config(path, CheckerConfig::default())
}

fn check_spec_file_allow_deadlock(path: &Path) -> CheckResult {
    let config = CheckerConfig {
        allow_deadlock: true,
        ..Default::default()
    };
    check_spec_file_with_config(path, config)
}

fn check_spec_file_with_config(path: &Path, mut config: CheckerConfig) -> CheckResult {
    if inference_engine_selected() {
        config.use_inference_engine = true;
    }
    check_loaded(path, config)
}

/// Parse a spec (with its adjacent cfg) and check it under exactly the engine the
/// caller's config names — no `TLA_ENGINE` override. Used by the differential test
/// that must exercise both engines in one process.
fn check_loaded(path: &Path, config: CheckerConfig) -> CheckResult {
    tla_checker::modules::sharing_module_parses(|| check_loaded_spec(path, config))
}

fn check_loaded_spec(path: &Path, mut config: CheckerConfig) -> CheckResult {
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let mut spec = match parse(&input) {
        Ok(s) => s,
        Err(e) => panic!("parse error in {}: {}", path.display(), e.message),
    };
    if let Err(message) = tla_checker::modules::merge_extended_declarations(&mut spec, path) {
        return CheckResult::PrepareError(PrepareSpecError::ModuleParse(message));
    }
    config.spec_path = Some(path.to_path_buf());
    let mut domains = Env::new();
    let cfg_path = path.with_extension("cfg");
    if cfg_path.exists() {
        let cfg_input = fs::read_to_string(&cfg_path).expect("failed to read cfg file");
        let tlc_cfg = parse_cfg(&cfg_input).expect("failed to parse cfg");
        spec = match override_operators(&tlc_cfg, spec, &input, Some(path), &[]) {
            Ok(spec) => spec,
            Err(message) => {
                return CheckResult::PrepareError(PrepareSpecError::ConstantSubstitution(message));
            }
        };
        apply_config(
            &tlc_cfg,
            &mut spec,
            &mut domains,
            &mut config,
            &[],
            &[],
            false,
        )
        .expect("failed to apply config");
    }
    check(&spec, &domains, &config)
}

#[test]
fn test_should_pass_counter() {
    let path = Path::new("test_cases/should_pass/counter.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "counter.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_set_difference_identifier() {
    let path = Path::new("test_cases/should_pass/set_difference_identifier.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "a backslash before a name that is no predefined operator is set difference, got: {result:?}"
    );
}

#[test]
fn test_should_pass_recursive_fn_under_operator() {
    let path = Path::new("test_cases/should_pass/recursive_fn_under_operator.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "a recursive call under an operator such as * must reuse the values computed so far, got: {result:?}"
    );
}

#[test]
fn test_should_pass_constant_expression_reuse() {
    let path = Path::new("test_cases/should_pass/constant_expressions/reuse.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 6),
        other => panic!(
            "a constant's value must not be reused for another state, bound value, instance or operator argument (TLC: 6 states), got: {other:?}"
        ),
    }
}

/// An expression that reads `@` and no state has another value for another `@`,
/// also inside a `LAMBDA`, a `LET` operator or function and a function constructor,
/// and where an `EXCEPT` in an `EXCEPT` binds `@` again: its key and base read the
/// outer one. The counts are TLC's.
#[test]
fn test_should_pass_old_value_is_not_reused() {
    for (spec, states) in [
        ("chosen", 81),
        ("filtered", 4096),
        ("constructed", 25),
        ("joined", 16),
        ("nested", 183),
        ("binders", 81),
    ] {
        let path = format!("test_cases/should_pass/old_value_reuse/{spec}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            match result {
                CheckResult::Ok(stats) => assert_eq!(
                    stats.distinct_states, states,
                    "{spec} inference={inference}: TLC finds {states} distinct states"
                ),
                other => panic!("{spec} should pass, inference={inference}, got: {other:?}"),
            }
        }
    }
}

/// `DOMAIN g` of a function `g` that divides by zero for one value of `@`, read by `g`
/// itself or by an operator it calls, is the set after its `\in`. TLC reports the
/// division by zero.
#[test]
fn test_should_pass_domain_of_a_function_of_the_old_value() {
    for spec in ["domain", "domain_through_operator"] {
        let path = format!("test_cases/should_pass/old_value_reuse/{spec}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == 25),
                "{spec} inference={inference}: expected 25 distinct states, got: {result:?}"
            );
        }
    }
}

/// A value found for `0..100` is not the one for `Nat`, which holds 500 as well and is
/// enumerated within that range: as an operand, inside a tuple and as the argument of a
/// function definition, also when the two are applied in turn. The counts are TLC's, but for `points` and `alternating`: TLC cannot decide
/// `Nat \in SUBSET Int`, which is TRUE.
#[test]
fn test_should_pass_a_value_for_an_interval_is_not_reused_for_nat() {
    for (spec, states) in [
        ("operand", 6),
        ("member", 6),
        ("points", 6),
        ("alternating", 4),
    ] {
        let path = format!("test_cases/should_pass/nat_value_reuse/{spec}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            match result {
                CheckResult::Ok(stats) => assert_eq!(
                    stats.distinct_states, states,
                    "{spec} inference={inference}: TLC finds {states} distinct states"
                ),
                other => panic!("{spec} should pass, inference={inference}, got: {other:?}"),
            }
        }
    }
}

/// The limit is `0..100` in the first four states and `Nat` in the fifth, where TLC
/// reports `Inv` violated.
#[test]
fn test_should_violate_a_limit_that_becomes_nat() {
    let path = "test_cases/should_violate/nat_value_reuse/limit.tla";
    for (inference, result) in check_on_both_engines(path) {
        match result {
            CheckResult::InvariantViolation(counterexample, _) => assert_eq!(
                counterexample.trace.len(),
                5,
                "inference={inference}: TLC finds the violation at depth 5"
            ),
            other => panic!("Inv is violated, inference={inference}, got: {other:?}"),
        }
    }
}

/// The quantifier over `Nat` in the fifth state enumerates `Nat` even after the same one
/// over `0..100`, so the search warns about it.
#[test]
fn test_enumerating_nat_after_an_equal_interval_is_noted() {
    let path = Path::new("test_cases/should_pass/nat_value_reuse/enumerated.tla");
    tla_checker::eval::reset_bounded_integer_notes();
    let result = check_spec_file(path);
    assert!(matches!(result, CheckResult::Ok(_)), "{result:?}");
    let warnings = tla_checker::eval::bounded_integer_warnings();
    assert_eq!(warnings.len(), 1, "{warnings:?}");
    assert!(
        warnings[0].starts_with("Nat was enumerated"),
        "{warnings:?}"
    );
}

/// Evaluating the constants of this spec again in each of its 2001 states takes
/// 27 s in a release build.
#[test]
fn test_should_pass_costly_constant_expressions_are_evaluated_once() {
    let path = Path::new("test_cases/should_pass/constant_expressions/costly.tla");
    let started = std::time::Instant::now();
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2001),
        other => panic!("TLC finds 2001 states and no error, got: {other:?}"),
    }
    let elapsed = started.elapsed();
    assert!(elapsed.as_secs() < 10, "took {elapsed:?}");
}

/// Looking at each `LET` of a chain of calls again for every call around it takes
/// 27 s in a release build, and twice as long for each further call.
#[test]
fn test_should_pass_let_chain_with_instance() {
    let path = Path::new("test_cases/should_pass/let_chain_with_instance/Chain.tla");
    let started = std::time::Instant::now();
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 61),
        other => panic!("TLC finds 61 states and no error, got: {other:?}"),
    }
    let elapsed = started.elapsed();
    assert!(elapsed.as_secs() < 10, "took {elapsed:?}");
}

#[test]
fn test_should_pass_let_recursive_after_definition() {
    let path = Path::new("test_cases/should_pass/let_recursive_after_definition.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 14),
        other => panic!(
            "RECURSIVE after another LET definition declares the operators defined after it (TLC: 14 states), got: {other:?}"
        ),
    }
}

#[test]
fn test_should_pass_set_map_multi_name_binder() {
    let path = Path::new("test_cases/should_pass/set_map_multi_name_binder.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 29),
        other => panic!(
            "each name of `a, b \\in S` in a set map ranges over S (TLC: 29 states), got: {other:?}"
        ),
    }
}

#[test]
fn test_should_pass_subexpression_selector() {
    let path = Path::new("test_cases/should_pass/subexpression_selector.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 5),
        other => panic!("`Op!:` is the body of Op (TLC: 5 states), got: {other:?}"),
    }
}

#[test]
fn test_should_pass_subexpression_selector_binder_arguments() {
    let path = Path::new("test_cases/should_pass/subexpression_selector_binder_arguments.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        other => panic!(
            "`Op(\\E a \\in S, b \\in T : P)!:` and `Ap(LAMBDA a, b : e, x)!:` give Op one argument (TLC: 2 states), got: {other:?}"
        ),
    }
}

#[test]
fn test_should_pass_subexpression_positional() {
    for (inference, result) in
        check_on_both_engines("test_cases/should_pass/subexpression_positional.tla")
    {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 3),
            "inference engine: {inference}: `Op!n`, `Op!<<`, `Op!(e)` and `Op!lab` select as in SANY, in ASSUME, NEXT, INVARIANT and PROPERTY (TLC: 3 distinct states, no error), got: {result:?}"
        );
    }
}

#[test]
fn test_should_pass_subexpression_imported() {
    for (inference, result) in check_on_both_engines(
        "test_cases/should_pass/subexpression_imported/subexpression_imported.tla",
    ) {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 3),
            "inference engine: {inference}: `Op!n` of a definition the spec extends, one a module it extends selects from, and `I!Op!n` of an instance (TLC: 3 distinct states, no error), got: {result:?}"
        );
    }
}

#[test]
fn test_should_pass_subexpression_operators() {
    for (inference, result) in check_on_both_engines(
        "test_cases/should_pass/subexpression_operators/subexpression_operators.tla",
    ) {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 2),
            "inference engine: {inference}: `Op!n` numbers operands by SANY's precedence ranges, through user `&`, `|`, `$`, `\\circ`, the prefix form `&(a, b)` and qualified calls `I!+(a, b)` (TLC: 2 distinct states, no error), got: {result:?}"
        );
    }
}

#[test]
fn test_should_pass_subexpression_scope() {
    for (inference, result) in
        check_on_both_engines("test_cases/should_pass/subexpression_scope/subexpression_scope.tla")
    {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 1),
            "inference engine: {inference}: a chain of `\\X` is one operator, the arms after a nested `CASE` are its own, and the selected part keeps the scope of its definition, which later definitions `k`, `a`, `y` do not capture (TLC: 1 distinct state, no error), got: {result:?}"
        );
    }
}

#[test]
fn test_should_pass_subexpression_nested_instance() {
    for (inference, result) in check_on_both_engines(
        "test_cases/should_pass/subexpression_nested_instance/subexpression_nested_instance.tla",
    ) {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 1),
            "inference engine: {inference}: an instanced module selects from its own instance (`B!Op!2`, `B!Op!3!(1)`) (TLC: 1 distinct state, no error), got: {result:?}"
        );
    }
}

#[test]
fn test_should_violate_subexpression_positional_conjunct() {
    for (inference, result) in
        check_on_both_engines("test_cases/should_violate/subexpression_positional_conjunct.tla")
    {
        match result {
            CheckResult::InvariantViolation(cex, _) => {
                let last = cex.trace.last().and_then(|state| state.values.first());
                assert_eq!(cex.trace.len(), 3, "inference engine: {inference}");
                assert_eq!(last, Some(&Value::Int(2)), "inference engine: {inference}");
            }
            other => panic!(
                "inference engine: {inference}: `TypeOK!2` is `x < 2`, which TLC finds violated at x = 2 after 3 states, got: {other:?}"
            ),
        }
    }
}

#[test]
fn test_should_error_subexpression_positional_misuse() {
    assert_rejected_definitions(
        "subexpression_positional_misuse",
        &[
            (
                "OutOfRange",
                "nonexistent operand specified by `argument selector 3`",
                11,
                15,
            ),
            (
                "Zero",
                "nonexistent operand specified by `argument selector 0`",
                12,
                9,
            ),
            ("OfVariable", "cannot take subexpression of `y`", 13, 15),
            (
                "OfLiteral",
                "selecting subexpression of expression that has none",
                14,
                14,
            ),
            ("OfOther", "selecting OTHER in a CASE statement", 15, 12),
            (
                "OfExcept",
                "selecting subexpression of an EXCEPT is not supported",
                16,
                13,
            ),
            ("NoLabel", "cannot find label `missing`", 17, 12),
            (
                "BoundCount",
                "selector with 2 argument(s) used for quantifier with 1 bound identifier(s)",
                18,
                15,
            ),
            (
                "NoArguments",
                "the operator Param requires 1 arguments",
                19,
                16,
            ),
            (
                "OfNestedCase",
                "nonexistent operand specified by `argument selector 3`",
                21,
                17,
            ),
            (
                "ThirdOfTrio",
                "nonexistent operand specified by `>>`",
                25,
                16,
            ),
        ],
    );
}

#[test]
fn test_should_error_subexpression_imported_misuse() {
    let path = Path::new(
        "test_cases/should_error/subexpression_imported_misuse/subexpression_imported_misuse.tla",
    );
    let input = fs::read_to_string(path).expect("fixture read");
    let mut spec = parse(&input).expect("the fixture parses");
    tla_checker::modules::merge_extended_declarations(&mut spec, path)
        .expect("the extended module loads");
    for (name, message, line, column) in [
        (
            "Inv!3",
            "nonexistent operand specified by `argument selector 3`",
            3,
            12,
        ),
        ("y!1", "cannot take subexpression of `y`", 4, 15),
        ("Foo!1", "unknown operator `Foo`", 5, 12),
    ] {
        let unparsed = spec
            .unparsed_definition(name)
            .unwrap_or_else(|| panic!("{name} must not select a subexpression, as in SANY"));
        assert!(unparsed.message.contains(message), "{name}: {unparsed:?}");
        assert_eq!((unparsed.line, unparsed.column), (line, column), "{name}");
    }
}

/// The definitions of a `test_cases/should_error` fixture that SANY rejects, each
/// with the message and the line and column tla-rs reports it at, are recorded as
/// unparsed, and the fixture's cfg invariant, which uses only the definitions
/// that parse, holds in its one state.
fn assert_rejected_definitions(fixture: &str, rejected: &[(&str, &str, usize, usize)]) {
    let path = format!("test_cases/should_error/{fixture}.tla");
    let input = fs::read_to_string(&path).expect("fixture read");
    let spec = parse(&input).expect("a definition that fails to parse does not fail the module");
    for (name, message, line, column) in rejected {
        let unparsed = spec
            .unparsed_definition(name)
            .unwrap_or_else(|| panic!("{name} must not parse, as in SANY"));
        assert!(unparsed.message.contains(message), "{name}: {unparsed:?}");
        assert_eq!((unparsed.line, unparsed.column), (*line, *column), "{name}");
    }
    match check_spec_file(Path::new(&path)) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
        other => panic!("the definitions that parse must hold, got: {other:?}"),
    }
}

#[test]
fn test_should_error_bound_name_defined_twice() {
    let twice = "multiply-defined symbol 'a'";
    assert_rejected_definitions(
        "bound_name_defined_twice",
        &[
            ("MapNames", twice, 4, 21),
            ("MapBounds", twice, 5, 31),
            ("MapTuple", twice, 6, 43),
            ("ForallNames", twice, 7, 22),
            ("ForallBounds", twice, 8, 32),
            ("ExistsTuple", twice, 9, 44),
            ("FnNames", twice, 10, 16),
            ("FnBounds", twice, 11, 26),
            ("fn", twice, 12, 16),
        ],
    );
}

#[test]
fn test_should_error_tuple_binder_with_names() {
    let shared = "a tuple of bound names cannot share its `\\in` with other names";
    assert_rejected_definitions(
        "tuple_binder_with_names",
        &[
            ("MapTupleFirst", shared, 4, 31),
            ("MapTupleLast", shared, 5, 33),
            ("FnTupleFirst", shared, 6, 18),
            ("ForallTupleFirst", shared, 7, 24),
            ("ExistsTupleLast", shared, 8, 26),
        ],
    );
}

#[test]
fn test_should_error_let_recursive_redeclared() {
    let multiple = "multiple declarations or definitions for symbol G";
    let defined = "operator G already defined or declared";
    assert_rejected_definitions(
        "let_recursive_redeclared",
        &[
            ("DefinedThenDeclared", multiple, 4, 49),
            ("DefinedTwice", defined, 5, 29),
            ("RecursiveDefinedTwice", defined, 6, 57),
            ("DeclaredTwice", multiple, 7, 48),
            ("DeclaredTwiceInOne", multiple, 8, 43),
            (
                "OtherArity",
                "definition of G has different arity than its RECURSIVE declaration",
                9,
                35,
            ),
            (
                "DeclaredNotDefined",
                "symbol G declared in RECURSIVE statement but not defined",
                10,
                45,
            ),
        ],
    );
}

#[test]
fn test_should_error_subexpression_selector_misuse() {
    assert_rejected_definitions(
        "subexpression_selector_misuse",
        &[
            ("OfVariable", "cannot take subexpression of `x`", 7, 15),
            ("OfConstant", "cannot take subexpression of `C`", 8, 15),
            ("OfQuantified", "cannot take subexpression of `b`", 9, 33),
            ("OfFiltered", "cannot take subexpression of `b`", 10, 29),
            ("OfMapped", "cannot take subexpression of `b`", 11, 14),
            (
                "OfFunctionBound",
                "cannot take subexpression of `b`",
                12,
                36,
            ),
            ("OfParameter", "cannot take subexpression of `p`", 13, 19),
            (
                "NoArguments",
                "the operator Op requires 1 arguments",
                14,
                16,
            ),
            (
                "TooManyArguments",
                "function Op expects 1 args, got 2",
                15,
                1,
            ),
            (
                "ArgumentsOfConstantOperator",
                "the operator Y requires 0 arguments",
                16,
                33,
            ),
            (
                "LetNoArguments",
                "the operator L requires 1 arguments",
                17,
                36,
            ),
            (
                "LetTooManyArguments",
                "the operator L requires 1 arguments",
                18,
                42,
            ),
            (
                "Twice",
                "`!:` can be used only after the name of an operator",
                19,
                12,
            ),
        ],
    );
}

#[test]
fn test_should_error_subexpression_selector_not_a_name() {
    let not_a_name = "`!:` can be used only after the name of an operator";
    assert_rejected_definitions(
        "subexpression_selector_not_a_name",
        &[
            ("Parenthesized", not_a_name, 5, 21),
            ("Primed", not_a_name, 6, 13),
        ],
    );
}

#[test]
fn test_should_pass_fn_constructor_let_binding() {
    let path = Path::new("test_cases/should_pass/fn_constructor_let_binding.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "a LET inside a function constructor must be lazy and capture-free, got: {result:?}"
    );
}

#[test]
fn test_should_pass_fn_constructor_shadowed_parameter() {
    let path = Path::new("test_cases/should_pass/fn_constructor_shadowed_parameter.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "an operator argument inside a function constructor must not be captured by a same-named caller parameter, got: {result:?}"
    );
}

#[test]
fn test_should_pass_user_infix_ops() {
    let path = Path::new("test_cases/should_pass/user_infix_ops.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "user_infix_ops.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_recursive_infix() {
    for name in ["recursive_infix", "recursive_infix_action"] {
        let path = format!("test_cases/should_pass/{name}.tla");
        match check_spec_file_allow_deadlock(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4, "{name}"),
            other => panic!("{name} should pass with 4 states, got: {other:?}"),
        }
    }
}

#[test]
fn test_should_pass_symbol_infix_ops() {
    let path = Path::new("test_cases/should_pass/symbol_infix_ops.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        other => panic!("symbol_infix_ops.tla should pass with 2 states, got: {other:?}"),
    }
}

#[test]
fn test_should_pass_symbol_infix_overrides() {
    let path = Path::new("test_cases/should_pass/symbol_infix_overrides.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
        other => panic!("symbol_infix_overrides.tla should pass with 1 state, got: {other:?}"),
    }
}

#[test]
fn test_should_pass_symbol_infix_extended() {
    let path = Path::new("test_cases/should_pass/symbol_infix_extended/symbol_infix_extended.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
        other => panic!(
            ":>, @@ and \\oplus defined in an extended module apply in the modules extending it, got: {other:?}"
        ),
    }
}

#[test]
fn test_should_pass_symbol_infix_local() {
    let path = Path::new("test_cases/should_pass/symbol_infix_local/symbol_infix_local.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
        other => {
            panic!("a LOCAL :> is not seen by the modules extending its module, got: {other:?}")
        }
    }
}

#[test]
fn test_should_pass_symbol_infix_extended_override() {
    let path = Path::new(
        "test_cases/should_pass/symbol_infix_extended_override/symbol_infix_extended_override.tla",
    );
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
        other => panic!(
            "the cfg's N <- Four holds in a module parsed again for an inherited :>, got: {other:?}"
        ),
    }
}

#[test]
fn test_should_pass_symbol_infix_instanced() {
    let path =
        Path::new("test_cases/should_pass/symbol_infix_instanced/symbol_infix_instanced.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
        other => panic!(
            ":>, @@, \\oplus and \\prec defined in a module brought in by INSTANCE apply, got: {other:?}"
        ),
    }
}

/// A plain definition named `o` (an identifier, or an operator in prefix form)
/// brought in by `EXTENDS`, `INSTANCE` or `LOCAL INSTANCE` does not define `\o`,
/// also in a module that inherits `\o` itself.
#[test]
fn test_should_pass_symbol_infix_identifier_named_like_an_operator() {
    for name in [
        "symbol_infix_identifier_extends",
        "symbol_infix_identifier_instance",
        "symbol_infix_identifier_local_instance",
        "symbol_infix_identifier_inherited",
    ] {
        let path = format!("test_cases/should_pass/{name}/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
            other => panic!("{name}: an identifier o is not the infix \\o, got: {other:?}"),
        }
    }
}

#[test]
fn test_should_pass_symbol_infix_local_instance() {
    let path = Path::new(
        "test_cases/should_pass/symbol_infix_local_instance/symbol_infix_local_instance.tla",
    );
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
        other => {
            panic!("infix operators of a LOCAL INSTANCE apply in its module only, got: {other:?}")
        }
    }
}

#[test]
fn test_should_pass_prefix_minus_precedence() {
    let path = Path::new("test_cases/should_pass/prefix_minus_precedence.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
        other => panic!("a prefix minus applies to a whole product, as in SANY, got: {other:?}"),
    }
}

#[test]
fn test_should_violate_symbol_infix_invariant() {
    let path = Path::new("test_cases/should_violate/symbol_infix_invariant.tla");
    match check_spec_file(path) {
        CheckResult::InvariantViolation(cex, _) => {
            let x = cex.trace.last().and_then(|s| s.values.first());
            assert_eq!(x, Some(&Value::Int(1)));
        }
        other => panic!("symbol_infix_invariant.tla should violate at x = 1, got: {other:?}"),
    }
}

#[test]
fn test_should_pass_invariant_identifier() {
    let path = Path::new("test_cases/should_pass/invariant_identifier.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("Invariant is an ordinary identifier, got: {other:?}"),
    }
}

#[test]
fn test_should_violate_invariant_identifier() {
    let path = Path::new("test_cases/should_violate/invariant_identifier.tla");
    match check_spec_file(path) {
        CheckResult::InvariantViolation(cex, _) => {
            assert_eq!(cex.trace.len(), 3);
            let x = cex.trace.last().and_then(|s| s.values.first());
            assert_eq!(x, Some(&Value::Int(2)));
        }
        other => panic!("Inv2 through Invariant should fail at x = 2, got: {other:?}"),
    }
}

#[test]
fn test_should_error_symbol_infix_undefined() {
    let path = Path::new("test_cases/should_error/symbol_infix_undefined.tla");
    match check_spec_file(path) {
        CheckResult::NextError(e, ..) => {
            assert!(
                e.to_string().contains("undefined custom operator: --"),
                "got: {e}"
            )
        }
        other => panic!("symbol_infix_undefined.tla must fail on `--`, got: {other:?}"),
    }
}

/// Infix operators defined in a `LET`, named by a backslash word, a symbol, or a
/// symbol built in elsewhere (`\o`, `\oplus`, `:>`, `@@`), used in its body, in a
/// later definition of the same `LET`, in a nested `LET` and in `Next` (TLC: 3
/// distinct states, no error), under both engines.
#[test]
fn test_should_pass_let_infix_definitions_on_both_engines() {
    let path = Path::new("test_cases/should_pass/let_infix_definitions.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
            other => panic!(
                "let_infix_definitions.tla (inference: {use_inference_engine}) should pass, got: {other:?}"
            ),
        }
    }
}

/// `\circ` is `\o`: on sequences and strings, at its precedence, in prefix form,
/// defined under either name and used under the other, and as an operator
/// parameter. `&`, `&&` and `|` are user-definable infix operators with SANY's
/// precedence and associativity, defined at the top level, `LOCAL`, in a `LET`,
/// in an extended or instanced module, applied in prefix form `&(a, b)` and
/// `I!&(a, b)`, and as an operator parameter. In prefix form `-(a, b)` is
/// `a - b`, and an argument may bind names (`=(\A a, b \in S : P, TRUE)`);
/// `I!+(a, b)` and `I!\o(a, b)` apply the standard operators the instanced
/// module extends (#523), and `I!\prec(a, b)`, `P(0)!\prec(a, b)` and
/// `I!**(a, b)` the module's infix definitions (#476) (TLC: no error, distinct
/// states as listed), under both engines.
#[test]
fn test_should_pass_circ_and_ampersand_on_both_engines() {
    for (fixture, distinct) in [
        ("circ_sequences", 3),
        ("circ_defined", 1),
        ("o_defined_used_as_circ", 1),
        ("circ_operator_parameter", 1),
        ("ampersand_infix", 3),
        ("ampersand_let_local", 1),
        ("ampersand_extends", 1),
        ("ampersand_instance", 1),
        ("prefix_form_arguments", 1),
        ("qualified_standard_infix", 1),
        ("qualified_custom_infix", 1),
    ] {
        let path = format!("test_cases/should_pass/circ_and_ampersand/{fixture}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.states_explored == distinct),
                "{fixture} (inference engine: {inference}): TLC finds {distinct} distinct states, got: {result:?}"
            );
        }
    }
}

/// `Op!+(a, b)` where `Op` is not an instance, `I!+(a, b)` where the module of
/// `I` does not import Naturals, and `I!op(a, b)` where it has `op` only from a
/// `LOCAL INSTANCE` or a `LOCAL` definition, are errors, as in SANY ("Unknown
/// operator: `Nope!+'", "Cannot find label `+'", "Unknown operator: `I!\o'"),
/// under both engines; the module's own uses of
/// its `LOCAL` operators still apply them (TLC: 1 distinct state).
#[test]
fn test_should_error_qualified_symbol_the_prefix_does_not_show() {
    let fixture = |name: &str| format!("test_cases/should_error/qualified_symbol/{name}.tla");
    for (name, message) in [
        ("undeclared_instance", "instance Nope not found"),
        ("record_prefix", "qualified call requires instance name"),
        (
            "local_instance_symbol",
            "operator \\o not found in instance I",
        ),
        (
            "local_infix_definition",
            "operator \\prec not found in instance I",
        ),
        (
            "local_symbol_parameterized",
            "operator \\o not found in instance I",
        ),
        (
            "standard_module_not_imported",
            "operator + not found in instance I",
        ),
    ] {
        for (inference, result) in check_on_both_engines(&fixture(name)) {
            assert!(
                matches!(&result, CheckResult::InvariantError(error, ..) if error.to_string().contains(message)),
                "{name} (inference engine: {inference}): SANY rejects it, expected `{message}`, got: {result:?}"
            );
        }
    }
    for (inference, result) in check_on_both_engines(&fixture("local_definitions_used_inside")) {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 1),
            "inference engine: {inference}: TLC finds 1 distinct state, got: {result:?}"
        );
    }
}

/// A root that uses `|` defined by the module it extends fails to parse until
/// it is parsed again knowing `|`: no warning of the first parse survives.
#[test]
fn test_no_warning_for_an_infix_symbol_the_spec_extends() {
    let prepared = tla_checker::load::prepare_from_path(
        Path::new("test_cases/should_pass/circ_and_ampersand/ampersand_extends.tla"),
        None,
        &[],
    )
    .expect("the spec loads");
    let warnings: Vec<&str> = prepared
        .warnings
        .iter()
        .map(|warning| warning.value.as_str())
        .collect();
    assert!(warnings.is_empty(), "{warnings:?}");
}

/// `&` and `|` defined as infix operators conflict in precedence with `*` and `+`
/// as in SANY ("Precedence conflict between ops & ... and *").
#[test]
fn test_should_error_infix_symbol_precedence_conflict() {
    assert_rejected_definitions(
        "infix_symbol_precedence_conflict",
        &[
            (
                "AmpersandTimes",
                "precedence conflict between `&` and `*`",
                6,
                21,
            ),
            ("PlusPipe", "precedence conflict between `+` and `|`", 7, 15),
        ],
    );
}

/// A `LET` infix operator `\o` and an operator `o(p, q)` of the same `LET` or of
/// the module are different operators (TLC: no error), under both engines.
#[test]
fn test_should_pass_let_infix_beside_word_operator_on_both_engines() {
    let path = Path::new("test_cases/should_pass/let_infix_word_operator.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
            other => panic!(
                "let_infix_word_operator.tla (inference: {use_inference_engine}) should pass, got: {other:?}"
            ),
        }
    }
}

/// A `LET` infix definition is not in scope after its `LET` (TLC: "Couldn't
/// resolve infix operator symbol `\succ'").
#[test]
fn test_should_error_let_infix_out_of_scope() {
    let path = Path::new("test_cases/should_error/let_infix_out_of_scope.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::InvariantError(e, ..) => assert!(
                e.to_string().contains("undefined custom operator: \\succ"),
                "got: {e}"
            ),
            other => panic!(
                "let_infix_out_of_scope.tla (inference: {use_inference_engine}) must fail on `\\succ`, got: {other:?}"
            ),
        }
    }
}

/// Differential corpus for the continuation-passing walker. Each of
/// these is a next-state relation where a primed variable's value depends on
/// another primed variable, an operator argument, an IF, or a chain — the shapes
/// the candidate-inference engine under-approximates into a silent false pass.
/// The walker must reach the violating successor. Asserted only under the walker
/// engine, since the inference engine reports these as passing.
#[test]
fn test_walker_dependent_next_state_probes() {
    if inference_engine_selected() {
        return;
    }
    for name in [
        "dep_assign",
        "reverse_order",
        "if_rhs",
        "disj_dep",
        "seq_index",
        "quant_wrap",
        "five_chain",
    ] {
        let path = format!("test_cases/walker/{name}.tla");
        let result = check_spec_file_allow_deadlock(Path::new(&path));
        assert!(
            matches!(result, CheckResult::InvariantViolation(_, _)),
            "{name}.tla must reach the violating successor under the walker, got: {result:?}"
        );
    }
}

/// Indexed-prime assignment is a *constraint* on a repeated key path, not an
/// overwrite. `f'[1] = 5 /\ f'[1] = 6` is unsatisfiable, and a `\A` that assigns
/// every index must not be silently overwritten by a later `f'[i] = e`. An
/// overwriting walker fabricates a successor satisfying neither conjunct. A
/// distinct-key assignment (`f'[1] = 5 /\ f'[2] = 6`, a tla-rs extension TLC does
/// not have) must still work. Asserted only under the walker engine.
#[test]
fn test_walker_indexed_prime_is_a_constraint() {
    if inference_engine_selected() {
        return;
    }
    for name in ["indexed_conflict", "indexed_forall_conflict"] {
        let path = format!("test_cases/walker/{name}.tla");
        let result = check_spec_file_allow_deadlock(Path::new(&path));
        assert!(
            matches!(result, CheckResult::Ok(_)),
            "{name}.tla: conflicting indexed assignments are unsatisfiable and must \
             yield no successor, got: {result:?}"
        );
    }
    let distinct =
        check_spec_file_allow_deadlock(Path::new("test_cases/walker/indexed_distinct.tla"));
    assert!(
        matches!(distinct, CheckResult::InvariantViolation(_, _)),
        "distinct indexed assignments must still combine into one successor, got: {distinct:?}"
    );
}

/// Cross-scope variable capture. A continuation conjunct (`z' = i`) pushed under
/// an outer `\E i` must keep seeing that `i` even when it is discharged inside an
/// operator body that rebinds `i` (`Pick(a) == \E i \in {5,6} : a = i`). With one
/// flat env and no scope journal the walker fabricates a bogus counterexample on
/// a valid spec. Both specs are valid — no violation exists — so this asserts the
/// walker does *not* report one. Asserted only under the walker engine.
#[test]
fn test_walker_no_cross_scope_capture() {
    if inference_engine_selected() {
        return;
    }
    for name in ["capture_scope", "capture_disjunct"] {
        let path = format!("test_cases/walker/{name}.tla");
        let result = check_spec_file_allow_deadlock(Path::new(&path));
        assert!(
            matches!(result, CheckResult::Ok(_)),
            "{name}.tla is valid; the walker must not fabricate a counterexample by \
             capturing a rebound quantifier variable, got: {result:?}"
        );
    }
}

/// `ENABLED A` is `\E vars' : A`, so an action that does not constrain every
/// variable is still enabled — a partial assignment is a legitimate witness.
/// Routed through the walker with a partial-assignment completion rule (the
/// state-generating rule would wrongly demand totality). Asserted only under the
/// walker engine.
#[test]
fn test_walker_enabled_partial_assignment() {
    if inference_engine_selected() {
        return;
    }
    let violated =
        check_spec_file_allow_deadlock(Path::new("test_cases/walker/enabled_partial.tla"));
    assert!(
        matches!(violated, CheckResult::InvariantViolation(_, _)),
        "ENABLED of an action that leaves a variable free must be true, got: {violated:?}"
    );
    let holds = check_spec_file_allow_deadlock(Path::new("test_cases/walker/enabled_holds.tla"));
    assert!(
        matches!(holds, CheckResult::Ok(_)),
        "ENABLED must still hold where the action is genuinely enabled, got: {holds:?}"
    );
}

/// Init-phase differential corpus: an initial state reached only through `\E`
/// or `IF` is found by both engines (the inference engine dropped it, #289).
#[test]
fn test_walker_init_probes() {
    for name in ["init_disjunct", "init_exists", "init_if"] {
        let path = format!("test_cases/walker/{name}.tla");
        for use_inference_engine in [false, true] {
            let config = CheckerConfig {
                allow_deadlock: true,
                use_inference_engine,
                ..Default::default()
            };
            let result = check_loaded(Path::new(&path), config);
            assert!(
                matches!(result, CheckResult::InvariantViolation(_, _)),
                "{name}.tla (inference engine: {use_inference_engine}): the initial \
                 state must be reached, got: {result:?}"
            );
        }
    }
}

/// Both engines find TLC's initial states when `Init` reaches a variable through
/// `\E`, an operator call, a `RECURSIVE` operator (also one that recurses on
/// evaluated arguments), `IF` (only its taken branch when the condition
/// evaluates) or `LET` (#289, #256).
#[test]
fn test_should_pass_init_through_operators_on_both_engines() {
    for (name, states) in [
        ("init_exists_guard", 1),
        ("init_operator_membership", 2),
        ("init_recursive_equality", 2),
        ("init_if_branches", 3),
        ("init_let_exists", 3),
        ("init_recursive_disjunction", 3),
        ("init_if_untaken_branch", 1),
        ("init_recursive_countdown", 2),
        ("init_recursive_predicate", 3),
        ("init_recursion_without_assignment", 3),
        ("init_let_operator_calls", 3),
        ("init_nested_operator_call", 1),
        ("init_let_operator_alias", 2),
        ("init_let_operators_one_name", 2),
        ("init_recursive_variable_argument", 1),
        ("init_callee_parameter_shadows_alias", 4),
        ("init_inlined_parameter_shadows_alias", 4),
        ("init_growing_recursion_beside_assignment", 4),
        ("init_mutual_recursion", 3),
    ] {
        let path = format!("test_cases/should_pass/{name}.tla");
        for use_inference_engine in [false, true] {
            let config = CheckerConfig {
                use_inference_engine,
                ..Default::default()
            };
            let result = check_loaded(Path::new(&path), config);
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.states_explored == states),
                "{name}.tla (inference engine: {use_inference_engine}): expected {states} \
                 states, got: {result:?}"
            );
        }
    }
}

#[test]
fn test_should_pass_unchanged_bound_name_on_both_engines() {
    let path = Path::new("test_cases/should_pass/unchanged_bound_name/unchanged_bound_name.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        let result = check_loaded(path, config);
        assert!(
            matches!(&result, CheckResult::Ok(stats)
                if stats.states_explored == 192 && stats.transitions == 704),
            "unchanged_bound_name.tla (inference engine: {use_inference_engine}): expected 192 \
             states and 704 transitions, got: {result:?}"
        );
    }
}

/// `UNCHANGED` of an operator parameter or `LET` name bound to `t`, also through
/// an instance operator, contradicts `t' = t + 1`: every action is disabled, so
/// TLC finds 1 state, where `TLA_ENGINE=inference` failed with "undefined
/// variable".
#[test]
fn test_should_pass_unchanged_of_value_bound_name_on_both_engines() {
    let path = "test_cases/should_pass/unchanged_value_bound_name/unchanged_value_bound_name.tla";
    for (inference, result) in check_on_both_engines(path) {
        assert!(
            matches!(&result, CheckResult::Ok(stats)
                if stats.states_explored == 1 && stats.transitions == 0),
            "inference engine: {inference}: TLC finds 1 state, got: {result:?}"
        );
    }
}

#[test]
fn test_should_pass_let_operator_capture_and_operator_arguments_on_both_engines() {
    for (name, states, transitions) in [
        ("primed_parameter_let_operator", 2, 2),
        ("random_element_argument", 5, 5),
        ("higher_order_inner_binder", 3, 2),
        ("higher_order_free_name", 3, 2),
    ] {
        let path = format!("test_cases/should_pass/{name}.tla");
        for use_inference_engine in [false, true] {
            let config = CheckerConfig {
                use_inference_engine,
                ..Default::default()
            };
            let result = check_loaded(Path::new(&path), config);
            assert!(
                matches!(&result, CheckResult::Ok(stats)
                    if stats.states_explored == states && stats.transitions == transitions),
                "{name}.tla (inference engine: {use_inference_engine}): expected {states} \
                 states and {transitions} transitions, got: {result:?}"
            );
        }
    }
}

/// A parameterized `LET` operator (`LET Double(n) == n * 2 IN Double(x) < 8`)
/// used in an invariant must resolve on both engines — the parser encodes it as a
/// `_params` marker that the evaluator now expands into a definition.
#[test]
fn test_should_violate_let_operator_invariant() {
    let path = Path::new("test_cases/should_violate/let_operator_invariant.tla");
    assert!(
        matches!(check_spec_file(path), CheckResult::InvariantViolation(..)),
        "let_operator_invariant.tla must resolve the parameterized LET operator and violate"
    );
}

/// A parameterized `LET` operator defined and called on the right-hand side of a
/// next-state assignment — `x' = LET add10(a) == a + 10 IN add10(10)` — must
/// resolve, binding `x'` to `20`. The `LET` is the assignment's value expression,
/// not a wrapper around the action, and the call uses a literal argument.
#[test]
fn test_should_violate_let_operator_in_assignment_rhs() {
    let path = Path::new("test_cases/should_violate/let_operator_in_assignment_rhs.tla");
    match check_spec_file_allow_deadlock(path) {
        CheckResult::InvariantViolation(cex, _) => {
            let x = cex.trace.last().and_then(|s| s.values.first());
            assert_eq!(
                x,
                Some(&Value::Int(20)),
                "x' = LET add10(a) == a + 10 IN add10(10) must bind x to 20"
            );
        }
        other => panic!("expected InvariantViolation for #70, got {:?}", other),
    }
}

/// A `LET`-local operator or value must shadow a same-named top-level
/// definition. `LET G(n) == 0 IN G(x)` with a top-level `G(n) == 1000` must use
/// the local `0`, not the top-level `1000`. The parser inlines operator
/// applications from the top-level definitions, so it must skip a name that an
/// enclosing `LET` binds. Covers both the parameterized and the zero-arg form.
#[test]
fn test_should_pass_let_shadows_toplevel() {
    let path = Path::new("test_cases/should_pass/let_shadows_toplevel.tla");
    assert!(
        matches!(check_spec_file_allow_deadlock(path), CheckResult::Ok(_)),
        "let_shadows_toplevel.tla: LET-local G/c (== 0) must shadow the top-level (== 1000)"
    );
}

/// The other direction: a `LET`-local operator whose body *causes* a violation
/// the top-level definition would not. `LET G(n) == 1000 IN G(x) < 50` with a
/// top-level `G(n) == 0` must violate — if the top-level `0` were used it would
/// be a false pass.
#[test]
fn test_should_violate_let_shadows_toplevel() {
    let path = Path::new("test_cases/should_violate/let_shadows_toplevel_violation.tla");
    assert!(
        matches!(check_spec_file(path), CheckResult::InvariantViolation(..)),
        "let_shadows_toplevel_violation.tla: the LET-local G (== 1000) must be used and violate"
    );
}

/// A parameterized `LET` operator in a next-state assignment
/// (`LET Bump(n) == n + 1 IN x' = Bump(x)`). The walker registers the operator as
/// a definition and enumerates the successor; the inference engine cannot infer a
/// candidate through the call, so this is asserted only under the walker.
#[test]
fn test_walker_let_operator_in_action() {
    if inference_engine_selected() {
        return;
    }
    let path = Path::new("test_cases/walker/let_operator_action.tla");
    assert!(
        matches!(
            check_spec_file_allow_deadlock(path),
            CheckResult::InvariantViolation(..)
        ),
        "the walker must enumerate `x' = Bump(x)` for a parameterized LET operator"
    );
}

/// An indexed assignment in Init with nothing to update — `Init == f[1] = 5`,
/// where `f` has no prior whole value and Init has no pre-state — cannot build
/// `f` and must be reported, not silently dropped. Dropping the branch is a
/// silent false pass when it is one disjunct of an otherwise-satisfiable Init.
/// Walker only; the legacy engine drops it silently.
#[test]
fn test_walker_init_indexed_without_base_is_loud() {
    if inference_engine_selected() {
        return;
    }
    let result =
        check_spec_file_allow_deadlock(Path::new("test_cases/walker/init_indexed_no_base.tla"));
    assert!(
        matches!(result, CheckResult::InitError(..)),
        "an indexed Init assignment with no base must be reported, got: {result:?}"
    );
}

/// Cliff guard: a wide prime-free guard (`\A i \in 1..24 : ...`) conjoined with a
/// single assignment. A structural walk of the guard branches on every inner
/// disjunct — O(2^24) dead work — before pruning. Hoisting prime-free conjuncts
/// evaluates the guard as one boolean instead, so the check finishes instantly.
/// Bound is generous to stay stable across machines while still catching a
/// return to exponential behaviour (which runs for minutes). Walker engine only.
#[test]
fn test_walker_hoists_prime_free_guard() {
    if inference_engine_selected() {
        return;
    }
    let start = std::time::Instant::now();
    let result = check_spec_file_allow_deadlock(Path::new("test_cases/walker/cliff_guard.tla"));
    let elapsed = start.elapsed();
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "cliff_guard.tla should pass, got: {result:?}"
    );
    assert!(
        elapsed.as_secs_f64() < 1.0,
        "cliff_guard.tla must not branch on the prime-free guard; took {elapsed:?}"
    );
}

/// The prime-free-guard hoist must still fire when the guard calls a recursive
/// operator (`Sum`). `contains_prime_ref` bails on the recursive cycle, and if it
/// bailed to "has a prime" the hoist would be skipped and the wide `\A` would
/// branch O(2^n). The recursive operator is prime-free, so the cycle contributes
/// no prime and the guard is hoisted. Walker only.
#[test]
fn test_walker_hoists_guard_with_recursive_operator() {
    if inference_engine_selected() {
        return;
    }
    let start = std::time::Instant::now();
    let result =
        check_spec_file_allow_deadlock(Path::new("test_cases/walker/cliff_guard_recursive.tla"));
    let elapsed = start.elapsed();
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "cliff_guard_recursive.tla should pass, got: {result:?}"
    );
    assert!(
        elapsed.as_secs_f64() < 1.0,
        "a prime-free guard calling a recursive operator must still hoist; took {elapsed:?}"
    );
}

/// A cliff guard followed by a side effect: TLC evaluates the constant `Guard`
/// once before the search and uses its value, so its `\/` under the wide `\A`
/// is not walked even though `TLCSet` follows it (#345). Walker only.
#[test]
fn test_walker_constant_guard_before_side_effect_is_not_walked() {
    if inference_engine_selected() {
        return;
    }
    let start = std::time::Instant::now();
    let result =
        check_spec_file_allow_deadlock(Path::new("test_cases/walker/cliff_guard_side_effect.tla"));
    let elapsed = start.elapsed();
    assert!(
        matches!(&result, CheckResult::Ok(stats) if stats.states_generated == 3),
        "TLC generates 3 states, got: {result:?}"
    );
    assert!(
        elapsed.as_secs_f64() < 1.0,
        "the constant guard must be evaluated as a value; took {elapsed:?}"
    );
}

/// A variable an action leaves unassigned is a malformed action: TLC raises a
/// hard error, and the inference engine silently drops the successor (a false
/// pass). The walker must fail loudly by default, and `--allow-unassigned-stutter`
/// must recover the lenient "unassigned means UNCHANGED" behaviour. Walker only.
#[test]
fn test_walker_unassigned_variable_is_loud() {
    if inference_engine_selected() {
        return;
    }
    let path = Path::new("test_cases/walker/unassigned_var.tla");

    let strict = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(strict, CheckResult::NextError(..)),
        "unassigned_var.tla must fail loudly when Bump leaves y unassigned, got: {strict:?}"
    );

    let lenient = check_spec_file_with_config(
        path,
        CheckerConfig {
            allow_deadlock: true,
            allow_unassigned_stutter: true,
            ..Default::default()
        },
    );
    assert!(
        matches!(lenient, CheckResult::Ok(_)),
        "--allow-unassigned-stutter must treat y as UNCHANGED, got: {lenient:?}"
    );
}

/// Indexed-prime membership `f'[k] \in S` enumerates the index over the set,
/// one successor per element — `f'[1] \in {5,6} /\ f'[2] = 0` reaches `[5,0]` and
/// `[6,0]`, so an invariant `f[1] # 5` is violated. The inference engine has no
/// arm for an indexed element and drops the successors (a clean pass, a false
/// pass); asserted only under the walker.
#[test]
fn test_walker_indexed_prime_membership() {
    if inference_engine_selected() {
        return;
    }
    let result = check_spec_file_allow_deadlock(Path::new("test_cases/walker/indexed_in.tla"));
    assert!(
        matches!(result, CheckResult::InvariantViolation(_, _)),
        "the walker must reach the successor `f'[1] \\in {{5,6}}` enumerates, got: {result:?}"
    );
}

/// A whole-variable prime assignment followed by an indexed reference to the
/// same variable is a *constraint* on the value already there, not an overwrite.
/// `f' = [i \in {1,2} |-> 9] /\ f'[1] = 5` is contradictory (`9 # 5`), so it has
/// no successor. The walker must not fabricate `[g EXCEPT ![1] = 5]`, which
/// satisfies the index but violates `f' = g` — a phantom successor and a false
/// pass. Both engines reach the same verdict here, so it is asserted on either.
#[test]
fn test_whole_assignment_then_index_is_a_constraint() {
    let result = check_spec_file(Path::new("test_cases/walker/whole_then_indexed.tla"));
    assert!(
        matches!(result, CheckResult::Deadlock(..)),
        "a whole assignment then a conflicting indexed constraint must yield no successor, \
         got: {result:?}"
    );
}

/// Engine-equivalence gate for the default flip. On well-formed specs the
/// inference engine handles correctly, the walker and the inference engine must
/// agree exactly: same reachable-state count, same transition count, and the same
/// per-action transition histogram (the "label histogram" — a stronger check than
/// the state count alone, since it pins which action produced each edge). Runs
/// both engines explicitly, so it is independent of `TLA_ENGINE`.
#[test]
fn test_engines_agree_on_known_correct_specs() {
    for name in [
        "official/TwoPhase",
        "should_pass/counter",
        "should_pass/two_bit",
        "should_pass/recursive_primed_argument",
    ] {
        let owned = format!("test_cases/{name}.tla");
        let path = Path::new(&owned);
        let cfg = |use_inference_engine| CheckerConfig {
            allow_deadlock: true,
            use_inference_engine,
            ..Default::default()
        };
        let walker = check_loaded(path, cfg(false));
        let infer = check_loaded(path, cfg(true));
        let (CheckResult::Ok(w), CheckResult::Ok(i)) = (&walker, &infer) else {
            panic!("{name}: both engines must complete; walker={walker:?} infer={infer:?}");
        };
        assert_eq!(
            w.states_explored, i.states_explored,
            "{name}: reachable-state count must match across engines"
        );
        assert_eq!(
            w.transitions, i.transitions,
            "{name}: transition count must match across engines"
        );
        assert_eq!(
            w.transitions_by_action, i.transitions_by_action,
            "{name}: per-action transition histogram must match across engines"
        );
    }
}

/// Actions defined in an extended module and referenced by name from the root
/// (`DStep /\ UNCHANGED <<...>>`) produce the same successors under both engines
/// (TLC: 10 distinct states).
#[test]
fn test_engines_agree_on_actions_from_extended_modules() {
    let path = Path::new("test_cases/should_pass/extends_variables/extends_variables.tla");
    let run = |use_inference_engine| {
        check_loaded(
            path,
            CheckerConfig {
                use_inference_engine,
                ..Default::default()
            },
        )
    };
    let (walker, infer) = (run(false), run(true));
    let (CheckResult::Ok(w), CheckResult::Ok(i)) = (&walker, &infer) else {
        panic!("both engines must complete; walker={walker:?} infer={infer:?}");
    };
    assert_eq!((w.states_explored, w.transitions), (10, 20));
    assert_eq!((i.states_explored, i.transitions), (10, 20));
}

/// A primed variable whose candidates depend on another primed variable
/// (`x' \in {1, 2} /\ y' = 2 * x'`, written inline, through a call of a root
/// definition, or through an operator of an extended module) takes every value the
/// other may take, under both engines: `y = 4` is reachable and violates `Inv`.
#[test]
fn test_engines_find_successors_that_depend_on_another_primed_variable() {
    for name in [
        "primed_dependency",
        "primed_dependency_call",
        "imported_op_primed_arg/imported_op_primed_arg",
    ] {
        let owned = format!("test_cases/should_violate/{name}.tla");
        let path = Path::new(&owned);
        for use_inference_engine in [false, true] {
            let config = CheckerConfig {
                use_inference_engine,
                ..Default::default()
            };
            let result = check_loaded(path, config);
            assert!(
                matches!(result, CheckResult::InvariantViolation(..)),
                "{name} (inference engine: {use_inference_engine}) must reach y = 4, got: {result:?}"
            );
        }
    }
}

#[test]
fn test_should_pass_counter_instantiated() {
    let path = Path::new("test_cases/should_pass/counter_instance.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "counter_instance.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_two_bit() {
    let path = Path::new("test_cases/should_pass/two_bit.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "two_bit.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_traffic_light() {
    let path = Path::new("test_cases/should_pass/traffic_light.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "traffic_light.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_membership_dispatch_is_shared() {
    let path = Path::new("test_cases/should_pass/membership_dispatch.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "nested structural sets must be decided the same way wherever `\\in` appears, \
         got: {:?}",
        result
    );
}

#[test]
fn test_membership_in_invariant_uses_shared_dispatch() {
    let path = Path::new("test_cases/should_pass/membership_in_invariant.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "invariants are evaluated by the context evaluator, which had its own weaker \
         copy of `\\in` — a bare invariant over SUBSET/Seq/[f: S]/[D -> R] is what \
         exercises that path, got: {:?}",
        result
    );
}

/// An equality between two primed variables assigns whichever side is unbound.
/// `x' = 1 /\ x' = y'` binds `x'` first, then `x' = y'` must bind `y'` to `x'`
/// (`= 1`), not evaluate the unbound `y'` as a constraint. Both engines and TLC
/// reach the successor `(1, 1)`, so the run has two states.
#[test]
fn test_equality_binds_unbound_prime() {
    let path = Path::new("test_cases/should_pass/equality_binds_unbound_prime.tla");
    match check_spec_file_allow_deadlock(path) {
        CheckResult::Ok(stats) => assert_eq!(
            stats.states_explored, 2,
            "x' = 1 /\\ x' = y' must bind y' and reach (1, 1)"
        ),
        other => panic!("equality_binds_unbound_prime.tla should pass, got: {other:?}"),
    }
}

/// `=` is symmetric, so `0 = x` in `Init` and `x + 1 = x'` in `Next` assign the
/// variable as `x = 0` and `x' = x + 1` do (#586). TLC assigns only the left operand
/// (Specifying Systems, page 238) and errors on both; with the operands swapped it
/// finds the same 3 distinct states.
#[test]
fn test_equality_assigns_a_right_hand_prime() {
    for (inference, result) in
        check_on_both_engines("test_cases/should_pass/equality_assigns_right_prime.tla")
    {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 3),
            "inference={inference}: `x + 1 = x'` is `x' = x + 1`, got: {result:?}"
        );
    }
}

/// An indexed assignment followed by a whole-variable assignment to the same
/// variable — `f'[1] = 5 /\ f' = g` — must let the whole assignment be
/// authoritative: `f' = g` (when `g[1] = 5`), not the partial value the indexed
/// assignment built from the current state. Building `f'` from the pre-state and
/// then rejecting the whole assignment as a mismatched constraint drops a valid
/// successor — a false pass. Both engines must reach the violating `<<5, 9>>`.
#[test]
fn test_indexed_then_whole_assignment_is_authoritative() {
    let path = Path::new("test_cases/should_violate/indexed_then_whole_assignment.tla");
    assert!(
        matches!(
            check_spec_file_allow_deadlock(path),
            CheckResult::InvariantViolation(..)
        ),
        "f'[1] = 5 /\\ f' = g must reach f' = g, not silently drop the successor"
    );
}

/// A second whole assignment after an indexed-then-whole override must be a full
/// equality constraint, not a partial path check: `f'[1] = 5 /\ f' = g /\ f' = h`
/// with `g # h` is unsatisfiable (no `f'` equals both), so TLC yields no successor
/// and the invariant holds. Once the first whole assignment makes `f'` authoritative
/// the walker must compare the second whole value in full, not merely at the earlier
/// indexed path — otherwise it emits a phantom successor and reports a spurious
/// violation. Both engines must find no violation.
#[test]
fn test_double_whole_after_indexed_is_full_equality() {
    let path = Path::new("test_cases/should_pass/double_whole_after_indexed.tla");
    assert!(
        matches!(check_spec_file_allow_deadlock(path), CheckResult::Ok(_)),
        "f' = g /\\ f' = h with g # h must yield no successor, not a phantom state"
    );
}

/// An indexed constraint on a whole-assigned variable whose index is outside the
/// value's domain — `f' = g /\ f'[k] = v` with `k` not in `DOMAIN g` — is an
/// out-of-domain application, which must be reported, not silently pruned as an
/// unsatisfiable constraint (a swallowed modeling error).
#[test]
fn test_indexed_out_of_domain_is_an_error() {
    let path = Path::new("test_cases/should_error/indexed_out_of_domain.tla");
    assert!(
        matches!(
            check_spec_file_allow_deadlock(path),
            CheckResult::NextError(..)
        ),
        "f'[5] with 5 not in the domain must be reported, not silently dropped"
    );
}

#[test]
fn test_next_from_non_enumerable_set_is_an_error() {
    let path = Path::new("test_cases/should_error/next_not_enumerable.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::NextError(..)),
        "`x' \\in Seq({{1,2}})` cannot enumerate successors, so it must be reported; \
         discarding the enumeration error leaves no candidates, the collector falls back \
         to the current value, and the run reports a clean pass over one state, got: {:?}",
        result
    );
}

#[test]
fn test_init_from_non_enumerable_set_is_an_error() {
    let path = Path::new("test_cases/should_error/init_not_enumerable.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::InitError(..)),
        "a non-enumerable Init source must name itself, not surface as the misleading \
         `no initial states found`, got: {:?}",
        result
    );
}

#[test]
fn test_membership_as_a_check_is_not_a_candidate_source() {
    let path = Path::new("test_cases/should_pass/membership_check_not_source.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "when another conjunct already determines the variable, `\\in` over a \
         non-enumerable set is only a membership test and must not be an error, got: {:?}",
        result
    );
}

#[test]
fn test_model_value_does_not_shadow_a_definition() {
    let path = Path::new("test_cases/should_violate/model_value_shadowing.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InvariantViolation(_, _)),
        "a model value named the same as an operator must not be bound over it — the \
         environment is consulted before definitions, so binding `Threshold` as a model \
         value makes `x < Threshold` compare against an atom and the run stops early, \
         got: {:?}",
        result
    );
}

#[test]
fn test_undefined_name_in_set_domain_is_reported() {
    let path = Path::new("test_cases/should_error/undefined_in_seq_domain.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::InvariantError(..)),
        "an undefined name in a `Seq(..)` domain must be reported even when the sequence \
         is empty; deferring the domain evaluation into the element loop makes the \
         invariant silently vacuous, got: {:?}",
        result
    );
}

#[test]
fn test_function_canonicality() {
    let path = Path::new("test_cases/should_pass/function_canonicality.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "every construct that builds a function must yield the canonical layout for its \
         domain: `f = [i \\in DOMAIN f |-> f[i]]` must hold for all of them, and equal \
         functions must collapse to one set element, got: {:?}",
        result
    );
}

#[test]
fn test_multi_update_except_threads_accumulated_result() {
    let path = Path::new("test_cases/should_pass/except_sequence.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "[f EXCEPT ![a] = e1, ![b] = e2] means [[f EXCEPT ![a] = e1] EXCEPT ![b] = e2], \
         so `@` in a later update sees the earlier updates, got: {:?}",
        result
    );
}

#[test]
fn test_model_value_conformance() {
    let path = Path::new("test_cases/should_pass/model_value_conformance.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "model-value semantics pinned to an actual TLC 2.19 run: a model value is never \
         equal to a same-named string, and a function over model values is not a record, \
         got: {:?}",
        result
    );
}

#[test]
fn test_tlc_conformance_functions() {
    let path = Path::new("test_cases/should_pass/tlc_conformance_functions.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "every invariant here is one probe from a differential corpus whose expected \
         answer was taken from an actual TLC 2.19 run; 31 of the 55 were wrong before \
         records, sequences and functions were unified, got: {:?}",
        result
    );
}

#[test]
fn test_function_identity_matches_tlc() {
    let path = Path::new("test_cases/should_pass/function_identity.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "a record, a sequence and the same function written with `:>` denote ONE value: \
         they must compare equal, dedup to one set element, and be interchangeable in \
         `[S -> T]`, `[f: T]`, witness search, field access and sequence operators, \
         got: {:?}",
        result
    );
}

#[test]
fn test_model_values_are_distinct_from_strings() {
    let path = Path::new("test_cases/should_pass/model_values_distinct.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "a model value must never equal a same-named string, got: {:?}",
        result
    );
}

#[test]
fn test_model_values_do_not_collapse_state_space() {
    let path = Path::new("test_cases/should_pass/model_value_state_space.tla");
    let result = check_spec_file(path);
    match result {
        CheckResult::Ok(stats) => assert_eq!(
            stats.states_explored, 16,
            "{{n1, \"n1\", n2, \"n2\"}} has 4 distinct members, so the powerset reached \
             is 16 states; conflating model values with strings collapses it to 4 and \
             silently skips reachable states"
        ),
        other => panic!("model_value_state_space.tla should pass, got: {:?}", other),
    }
}

#[test]
fn test_should_pass_except_sequence() {
    let path = Path::new("test_cases/should_pass/except_sequence.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "EXCEPT must work on sequences, including nested paths through \
         records and sequences in both directions, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_fn_merge_precedence() {
    let path = Path::new("test_cases/should_pass/fn_merge_precedence.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "`:>` binds tighter than `@@` but looser than `+` and `..`, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_record_as_function() {
    let path = Path::new("test_cases/should_pass/record_as_function.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "record_as_function.tla should pass (records are functions from field names), got: {:?}",
        result
    );
}

#[test]
fn test_negation_in_precedence() {
    let path = Path::new("test_cases/should_pass/negation_in.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "negation_in.tla should pass (~x \\in S parses as ~(x \\in S)), got: {:?}",
        result
    );
}

/// Operator-argument capture. `Mutate(c, d)` is called with the `\E`-bound
/// variable `c`, whose name also binds inside the body (`{c \in S : c # author}`,
/// `[c \in S |-> ...]`). Inlining the operator must not capture: `c # author`
/// must stay `c # <the argument>`, not collapse to `c # c`. If it captures,
/// `recipients` is always empty, no pending diagram is ever produced, and the
/// reachable violation is missed — a false pass. Must violate on either engine.
#[test]
fn test_should_violate_operator_arg_capture() {
    let path = Path::new("test_cases/should_violate/operator_arg_capture.tla");
    assert!(
        matches!(check_spec_file(path), CheckResult::InvariantViolation(..)),
        "operator_arg_capture.tla must reach the violation; a captured argument hides it"
    );
}

/// A `LET`/`IN` expression as a conjunction-list item must not swallow the next
/// item: `/\ x = LET f == 6 IN f` followed by `/\ y = 0` is two conjuncts, so
/// the `LET` body is just `f`. The next bullet, aligned at the list column, ends
/// the body. Here `x = 6 /\ y = 0`, so the invariant holds.
#[test]
fn test_should_pass_let_in_conjunction_list() {
    let path = Path::new("test_cases/should_pass/let_in_conjunction_list.tla");
    assert!(
        matches!(check_spec_file_allow_deadlock(path), CheckResult::Ok(_)),
        "a LET body must end at the next junction bullet, not swallow it"
    );
}

/// The companion to [`test_should_pass_let_in_conjunction_list`]: if the `LET`
/// body swallowed `/\ y = 0`, `y` would be unconstrained and this invariant
/// unreachable. Because the bullet ends the body, `y = 0` binds `y`, so `y = 6`
/// is violated — proving the second conjunct is parsed, not absorbed.
#[test]
fn test_should_violate_let_in_conjunction_list() {
    let path = Path::new("test_cases/should_violate/let_in_conjunction_list_violation.tla");
    assert!(
        matches!(
            check_spec_file_allow_deadlock(path),
            CheckResult::InvariantViolation(..)
        ),
        "the conjunct after a LET body must bind y, making y = 6 violated"
    );
}

/// An operator imported via `EXTENDS` and applied to a primed variable
/// (`IsTwice(y', x')`, with `IsTwice(a, b) == a = 2 * b`) must have its
/// argument treated as prime-bearing even though the operator body has no
/// prime. A same-file operator is inlined by the parser before use, so this
/// only surfaces across a module boundary: `contains_prime_ref` must inspect
/// the call arguments, not just recurse into the definition body, or the
/// conjunct that binds `y'` is skipped and the reachable violation is missed.
#[test]
fn test_should_violate_imported_op_primed_arg() {
    let path =
        Path::new("test_cases/should_violate/imported_op_primed_arg/imported_op_primed_arg.tla");
    assert!(
        matches!(
            check_spec_file_allow_deadlock(path),
            CheckResult::InvariantViolation(..)
        ),
        "a primed variable passed to an EXTENDS-imported operator must be visible"
    );
}

/// A set-image comprehension may bind more than one variable —
/// `{a * 10 + b : a \in {1, 2}, b \in {3, 4}}` ranges over the product of the
/// domains, yielding `{13, 14, 23, 24}`. The parser must accept the extra bounds
/// (not stop at the first comma) and enumerate every combination, so `x = 24` is
/// reachable and the invariant `x # 24` is violated.
#[test]
fn test_should_violate_multi_bound_set_comprehension() {
    let path = Path::new("test_cases/should_violate/multi_bound_set_comprehension.tla");
    assert!(
        matches!(
            check_spec_file_allow_deadlock(path),
            CheckResult::InvariantViolation(..)
        ),
        "{{e : x \\in S, y \\in T}} must enumerate the product of the domains"
    );
}

/// `<` immediately followed by a digit is the less-than operator, not a proof
/// step: `Val == x<3` is `x < 3`, a Bool. Previously the lexer mis-tokenized it
/// as a proof step (its closing `>` was optional), silently truncating `Val` to
/// `x` — then `y' = Val` assigned an Int, `y` never became TRUE, and the reachable
/// violation of `y # TRUE` was hidden as a silent pass. It must now be caught.
#[test]
fn test_should_violate_less_than_before_digit() {
    let path = Path::new("test_cases/should_violate/less_than_before_digit.tla");
    assert!(
        matches!(
            check_spec_file_allow_deadlock(path),
            CheckResult::InvariantViolation(..)
        ),
        "x<3 must lex as x < 3, so the reachable y = TRUE violates y # TRUE"
    );
}

#[test]
fn test_should_violate_counter_overflow() {
    let path = Path::new("test_cases/should_violate/counter_overflow.tla");
    let result = check_spec_file(path);
    match result {
        CheckResult::InvariantViolation(cex, _) => {
            assert_eq!(cex.violated_invariant, 0);
            assert!(cex.trace.len() >= 6, "trace should reach count=6");
        }
        other => panic!(
            "counter_overflow.tla should violate invariant, got: {:?}",
            other
        ),
    }
}

#[test]
fn test_should_violate_tuple_indexed_prime() {
    let path = Path::new("test_cases/should_violate/tuple_indexed_prime.tla");
    let result = check_spec_file_allow_deadlock(path);
    match result {
        CheckResult::InvariantViolation(cex, _) => {
            assert_eq!(cex.violated_invariant, 0);
        }
        other => panic!(
            "x'[1] = 5 must infer the successor <<5, 2>> and violate Inv; \
             a 0-based tuple index here yields no transitions and a false pass, got: {:?}",
            other
        ),
    }
}

#[test]
fn test_should_violate_two_bit_overflow() {
    let path = Path::new("test_cases/should_violate/two_bit_overflow.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InvariantViolation(_, _)),
        "two_bit_overflow.tla should violate invariant, got: {:?}",
        result
    );
}

#[test]
fn test_should_error_no_init() {
    let path = Path::new("test_cases/should_error/no_init.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(
            result,
            CheckResult::PrepareError(PrepareSpecError::MissingInit)
        ),
        "no_init.tla should report the missing Init, got: {:?}",
        result
    );
}

#[test]
fn test_should_error_no_next() {
    let path = Path::new("test_cases/should_error/no_next.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::NextError(..)),
        "no_next.tla should produce NextError for missing Next, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_counter_with_constant() {
    let path = Path::new("test_cases/should_pass/counter_with_max.tla");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let spec = parse(&input).expect("failed to parse spec");

    let mut domains = Env::new();
    domains.insert(Arc::from("MAX"), Value::Int(5));

    let config = CheckerConfig {
        allow_deadlock: true,
        ..Default::default()
    };
    let result = check(&spec, &domains, &config);

    assert!(
        matches!(result, CheckResult::Ok(_)),
        "counter_with_max.tla should pass with MAX=5, got: {:?}",
        result
    );
}

#[test]
fn test_should_error_missing_constant() {
    let path = Path::new("test_cases/should_pass/counter_with_max.tla");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let spec = parse(&input).expect("failed to parse spec");

    let domains = Env::new();
    let config = CheckerConfig::default();
    let result = check(&spec, &domains, &config);

    match result {
        CheckResult::PrepareError(PrepareSpecError::MissingConstants(missing)) => {
            assert!(missing.iter().any(|c| c.as_ref() == "MAX"));
        }
        other => panic!("should report missing constant MAX, got: {:?}", other),
    }
}

#[test]
fn test_should_pass_let_in_next() {
    let path = Path::new("test_cases/should_pass/let_in_next.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "let_in_next.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_case_next() {
    let path = Path::new("test_cases/should_pass/case_next.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "case_next.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_if_then_else_next() {
    let path = Path::new("test_cases/should_pass/if_then_else_next.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "if_then_else_next.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_complex_next() {
    let path = Path::new("test_cases/should_pass/complex_next.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "complex_next.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_recursive_factorial() {
    let path = Path::new("test_cases/should_pass/recursive_factorial.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "recursive_factorial.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_recursive_in_next() {
    let path = Path::new("test_cases/should_pass/recursive_in_next.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "recursive_in_next.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_recursive_dotdot() {
    let path = Path::new("test_cases/should_pass/recursive_dotdot.tla");
    let result = check_spec_file(path);
    match &result {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        _ => panic!("recursive_dotdot.tla should pass, got: {:?}", result),
    }
}

#[test]
fn test_should_pass_exponentiation() {
    let path = Path::new("test_cases/should_pass/exponentiation.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "exponentiation.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_assume_constraint() {
    let path = Path::new("test_cases/should_pass/assume_constraint.tla");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let spec = parse(&input).expect("failed to parse spec");

    let mut domains = Env::new();
    domains.insert(Arc::from("N"), Value::Int(5));

    let config = CheckerConfig {
        allow_deadlock: true,
        ..Default::default()
    };
    let result = check(&spec, &domains, &config);

    assert!(
        matches!(result, CheckResult::Ok(_)),
        "assume_constraint.tla with N=5 should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_fail_assume_constraint() {
    let path = Path::new("test_cases/should_pass/assume_constraint.tla");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let spec = parse(&input).expect("failed to parse spec");

    let mut domains = Env::new();
    domains.insert(Arc::from("N"), Value::Int(20));

    let config = CheckerConfig::default();
    let result = check(&spec, &domains, &config);

    assert!(
        matches!(
            result,
            CheckResult::PrepareError(PrepareSpecError::AssumeViolation(0))
        ),
        "assume_constraint.tla with N=20 should violate ASSUME, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_proper_subset() {
    let path = Path::new("test_cases/should_pass/proper_subset.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "proper_subset.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_unicode_operators() {
    let path = Path::new("test_cases/should_pass/unicode_operators.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "unicode_operators.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_lambda() {
    let path = Path::new("test_cases/should_pass/lambda.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "lambda.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_boolean_set() {
    let path = Path::new("test_cases/should_pass/boolean_set.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "boolean_set.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_is_finite_set() {
    let path = Path::new("test_cases/should_pass/is_finite_set.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "is_finite_set.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_lazy_subset_membership() {
    let path = Path::new("test_cases/should_pass/lazy_subset.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "lazy_subset.tla should pass (SUBSET membership evaluated lazily), got: {:?}",
        result
    );
}

#[test]
fn test_record_set_membership() {
    let path = Path::new("test_cases/should_pass/record_set_membership.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "record_set_membership.tla should pass (structural membership in [f: T] \
         record-type sets with an infinite Seq(T) field, via \\in / \\notin / \\subseteq), got: {:?}",
        result
    );
}

#[test]
fn test_symmetry_rejects_non_model_values() {
    let path = Path::new("test_cases/benchmark/symmetric_procs.tla");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let spec = parse(&input).expect("failed to parse spec");

    let proc_set: BTreeSet<Value> = ["p1", "p2", "p3"]
        .iter()
        .map(|s| Value::Str(Arc::from(*s)))
        .collect();

    let mut domains = Env::new();
    domains.insert(Arc::from("Proc"), Value::set(proc_set));

    let config = CheckerConfig {
        symmetric_constants: vec![Arc::from("Proc")],
        allow_deadlock: true,
        ..Default::default()
    };

    match check(&spec, &domains, &config) {
        CheckResult::PrepareError(PrepareSpecError::NonModelValueSymmetry(name, members)) => {
            assert_eq!(name.as_ref(), "Proc");
            assert_eq!(members.len(), 3);
        }
        other => panic!(
            "symmetry over a set of strings is unsound — it requires uninterpreted, \
             pairwise-distinct elements — and must be rejected, got: {:?}",
            other
        ),
    }
}

#[test]
fn test_symmetry_cfg_directive_reduces_states() {
    // exercises the cfg `SYMMETRY Name` parse + apply path end to end, which the
    // check()-level symmetry tests bypass. Three symmetric procs each counting 0..2
    // give 27 states unreduced; symmetry collapses them to the 10 distinct multisets.
    let path = Path::new("test_cases/should_pass/symmetry_cfg.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(
            stats.states_explored, 10,
            "cfg SYMMETRY must actually reduce the state space"
        ),
        other => panic!(
            "symmetry_cfg.tla should pass with reduction, got: {:?}",
            other
        ),
    }
}

#[test]
fn test_symmetry_reduces_states() {
    let path = Path::new("test_cases/benchmark/symmetric_procs.tla");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let spec = parse(&input).expect("failed to parse spec");

    let proc_set: BTreeSet<Value> = ["p1", "p2", "p3"]
        .iter()
        .map(|s| Value::Model(Arc::from(*s)))
        .collect();

    let mut domains = Env::new();
    domains.insert(Arc::from("Proc"), Value::set(proc_set));

    let config_no_sym = CheckerConfig {
        allow_deadlock: true,
        ..Default::default()
    };
    let result_no_sym = check(&spec, &domains, &config_no_sym);

    let config_sym = CheckerConfig {
        symmetric_constants: vec![Arc::from("Proc")],
        allow_deadlock: true,
        ..Default::default()
    };
    let result_sym = check(&spec, &domains, &config_sym);

    match (&result_no_sym, &result_sym) {
        (CheckResult::Ok(stats_no), CheckResult::Ok(stats_sym)) => {
            assert!(
                stats_sym.states_explored < stats_no.states_explored,
                "symmetry should reduce states: {} without, {} with",
                stats_no.states_explored,
                stats_sym.states_explored
            );
        }
        _ => panic!(
            "both should pass: no_sym={:?}, sym={:?}",
            result_no_sym, result_sym
        ),
    }
}

#[test]
fn test_should_pass_tlc_operators() {
    let path = Path::new("test_cases/should_pass/tlc_operators.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "tlc_operators.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_bags_operators() {
    let path = Path::new("test_cases/should_pass/bags_operators.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "bags_operators.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_bags_definitions() {
    let path = Path::new("test_cases/should_pass/bags_definitions.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "bags_definitions.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_tuple_binding_quantifier() {
    let path = Path::new("test_cases/should_pass/tuple_binding_quantifier.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "tuple_binding_quantifier.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_tuple_binding_comprehension() {
    let path = Path::new("test_cases/should_pass/tuple_binding_comprehension.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "tuple_binding_comprehension.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_error_duplicate_tuple_binder() {
    let input = r#"---- MODULE dup ----
VARIABLE x
Pairs == {<<1, 2>>}
Init == x = 0
Next == \E <<a, a>> \in Pairs : x' = a
===="#;
    let spec = parse(input).expect("a definition that fails to parse does not fail the module");
    let next = spec
        .unparsed_definition("Next")
        .expect("Next is recorded as unparsed");
    assert!(
        next.message.contains("multiply-defined symbol 'a'"),
        "{next:?}"
    );
    assert_eq!((next.line, next.column), (5, 12), "points at the binder");
}

/// An unbounded `CHOOSE` is an error, as in TLC (#190), where tla-rs used to
/// evaluate `CHOOSE v : v \notin S` and `CHOOSE v : v = e`.
#[test]
fn test_should_error_unbounded_choose() {
    let path = Path::new("test_cases/should_error/unbounded_choose.tla");
    match check_spec_file_allow_deadlock(path) {
        CheckResult::InvariantError(e, ..) | CheckResult::NextError(e, ..) => {
            assert!(e.to_string().contains("unbounded CHOOSE"), "got: {e}")
        }
        CheckResult::InitError(e, _) => {
            assert!(e.to_string().contains("unbounded CHOOSE"), "got: {e}")
        }
        other => panic!("unbounded_choose.tla must fail, got: {other:?}"),
    }
}

/// A cfg value for a definition replaces it, as TLC's `CONSTANT NoValue = NoValue`
/// does, so the unbounded `CHOOSE` it defines is never evaluated (#190).
#[test]
fn test_should_pass_unbounded_choose_override() {
    let path =
        Path::new("test_cases/should_pass/unbounded_choose_override/unbounded_choose_override.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("NoValue is the model value NoValue, got: {other:?}"),
    }
}

/// Unbounded `\A`, `\E`, `\AA` and `\EE` parse (#216): in definitions that are
/// never used, a `THEOREM` and an instanced module's `ASSUME` (Nano's
/// `\A data, oldHash, newHash : ...`) they are not evaluated, as in TLC (3
/// states).
#[test]
fn test_should_pass_unbounded_quantifiers() {
    let path = Path::new("test_cases/should_pass/unbounded_quantifiers/unbounded_quantifiers.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("unbounded_quantifiers.tla should pass, got: {other:?}"),
    }
}

/// A root `ASSUME` with an unbounded `\A` is evaluated and fails (#216), as TLC's
/// "attempted to evaluate an unbounded \A" with exit code 10.
#[test]
fn test_should_error_unbounded_quantifier_assume() {
    let path = Path::new("test_cases/should_error/unbounded_quantifier_assume.tla");
    let result = check_spec_file(path);
    match &result {
        CheckResult::PrepareError(PrepareSpecError::AssumeError(_, e)) => {
            assert!(e.to_string().contains("unbounded \\A a"), "got: {e}")
        }
        other => panic!("the ASSUME must fail to evaluate, got: {other:?}"),
    }
    assert_eq!(result.exit_status(false).code(), 10);
}

/// An unbounded `\E` in an invariant and an unbounded `\A` in `Init` fail when
/// evaluated (#216), as in TLC (exit code 75).
#[test]
fn test_should_error_unbounded_quantifier_evaluated() {
    let invariant = check_spec_file(Path::new(
        "test_cases/should_error/unbounded_quantifier_invariant.tla",
    ));
    match &invariant {
        CheckResult::InvariantError(e, ..) => {
            assert!(e.to_string().contains("unbounded \\E y"), "got: {e}")
        }
        other => panic!("the invariant must fail to evaluate, got: {other:?}"),
    }
    assert_eq!(invariant.exit_status(false).code(), 75);
    let init = check_spec_file(Path::new(
        "test_cases/should_error/unbounded_quantifier_init.tla",
    ));
    match &init {
        CheckResult::InitError(e, _) => {
            assert!(e.to_string().contains("unbounded \\A a"), "got: {e}")
        }
        other => panic!("Init must fail to evaluate, got: {other:?}"),
    }
    assert_eq!(init.exit_status(false).code(), 75);
}

/// SANY rejects an unbounded quantifier that binds a name twice or mixes bound and
/// unbounded names (#216).
#[test]
fn test_unbounded_quantifier_parse_errors() {
    let input =
        "---- MODULE M ----\nTwice == \\A a, a : a = a\nMixed == \\A a \\in {1}, b : a = b\n====\n";
    let spec = parse(input).expect("a definition that fails to parse does not fail the module");
    let twice = spec
        .unparsed_definition("Twice")
        .expect("Twice is recorded as unparsed");
    assert!(
        twice.message.contains("multiply-defined symbol 'a'"),
        "{twice:?}"
    );
    assert!(spec.unparsed_definition("Mixed").is_some());
}

#[test]
fn test_official_twophase() {
    let path = Path::new("test_cases/official/TwoPhase.tla");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let spec = parse(&input).expect("failed to parse spec");

    let rm_set: BTreeSet<Value> = ["r1", "r2"]
        .iter()
        .map(|s| Value::Str(Arc::from(*s)))
        .collect();

    let mut domains = Env::new();
    domains.insert(Arc::from("RM"), Value::set(rm_set));

    let config = CheckerConfig {
        allow_deadlock: true,
        ..Default::default()
    };
    let result = check(&spec, &domains, &config);

    assert!(
        matches!(result, CheckResult::Ok(_)),
        "TwoPhase.tla should pass, got: {:?}",
        result
    );
    assert!(
        !spec.invariants.is_empty(),
        "TwoPhase.tla should have TPTypeOK detected as invariant"
    );
}

#[test]
fn test_bitwise_and() {
    let path = Path::new("test_cases/should_pass/bitwise_and.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "bitwise_and.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_transitive_closure() {
    let path = Path::new("test_cases/should_pass/transitive_closure.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "transitive_closure.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_official_hanoi() {
    let path = Path::new("test_cases/official/Hanoi.tla");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let spec = parse(&input).expect("failed to parse spec");

    let mut domains = Env::new();
    domains.insert(Arc::from("D"), Value::Int(2));
    domains.insert(Arc::from("N"), Value::Int(3));

    let config = CheckerConfig {
        allow_deadlock: true,
        ..Default::default()
    };
    let result = check(&spec, &domains, &config);

    assert!(
        matches!(result, CheckResult::InvariantViolation { .. }),
        "Hanoi.tla should find solution (violate NotSolved), got: {:?}",
        result
    );
}

#[test]
fn test_official_queens() {
    let path = Path::new("test_cases/official/Queens.tla");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let spec = parse(&input).expect("failed to parse Queens.tla");

    let mut domains = Env::new();
    domains.insert(Arc::from("N"), Value::Int(4));

    let config = CheckerConfig {
        allow_deadlock: true,
        ..Default::default()
    };
    let result = check(&spec, &domains, &config);

    assert!(
        matches!(result, CheckResult::Ok(_)),
        "Queens.tla with N=4 should pass, got: {result:?}",
    );
}

#[test]
fn test_should_pass_no_initial_states() {
    let path = Path::new("test_cases/should_pass/no_initial_states.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == 0),
        "no_initial_states.tla has no behavior, so it should pass with 0 states, got: {result:?}",
    );
}

#[test]
fn test_should_error_init_error() {
    let path = Path::new("test_cases/should_error/init_error.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InitError(..)),
        "init_error.tla should produce InitError, got: {:?}",
        result
    );
}

/// An evaluation error in `Init` is reported by both engines, as by TLC ("The
/// second argument of \div is 0"), even when no candidate of the variable
/// evaluates (#236) or another branch of an `\E` gives one.
#[test]
fn test_should_error_init_evaluation_error_on_both_engines() {
    for name in [
        "inference_init_div_zero",
        "inference_init_exists_branch_error",
    ] {
        let path = format!("test_cases/should_error/{name}.tla");
        for use_inference_engine in [false, true] {
            let config = CheckerConfig {
                use_inference_engine,
                ..Default::default()
            };
            match check_loaded(Path::new(&path), config) {
                CheckResult::InitError(error, _) => assert!(
                    error.to_string().contains("division by zero"),
                    "{name}.tla (inference: {use_inference_engine}): {error}"
                ),
                other => panic!(
                    "{name}.tla (inference: {use_inference_engine}) must fail evaluating Init, got: {other:?}"
                ),
            }
        }
    }
}

/// An evaluation error in one branch of an `\E` after a guard conjunct of `Next`
/// is reported by both engines, as by TLC ("The second argument of % should be a
/// positive number"), rather than the branch being dropped (#297).
#[test]
fn test_should_error_next_exists_after_guard_on_both_engines() {
    let path = Path::new("test_cases/should_error/inference_next_exists_after_guard.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::NextError(error, ..) => assert!(
                error
                    .to_string()
                    .contains("second argument of % should be a positive number"),
                "inference: {use_inference_engine}: {error}"
            ),
            other => panic!(
                "inference_next_exists_after_guard.tla (inference: {use_inference_engine}) must fail evaluating Next, got: {other:?}"
            ),
        }
    }
}

/// Expressions that would fail behind a guard TLC respects (a false conjunct
/// before them, an `IF`/`CASE` branch not taken, a false `=>` antecedent, an
/// unused operator argument or `LET` definition) are not errors: TLC finds 5
/// distinct states and no error.
#[test]
fn test_should_pass_inference_guarded_errors_on_both_engines() {
    let path = Path::new("test_cases/should_pass/inference_guarded_errors.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 5),
            other => panic!(
                "inference_guarded_errors.tla (inference: {use_inference_engine}) should pass, got: {other:?}"
            ),
        }
    }
}

/// Checking where an evaluation error is reached does not evaluate a guard of
/// `Next` once more: its `TLCSet` runs as often as without the check, so
/// `TLCGet(1) <= 2` holds, as in TLC (2 distinct states, no error).
#[test]
fn test_should_pass_inference_guard_tlcset_once_on_both_engines() {
    let path = Path::new("test_cases/should_pass/inference_guard_tlcset_once.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
            other => panic!(
                "inference_guard_tlcset_once.tla (inference: {use_inference_engine}) should pass, got: {other:?}"
            ),
        }
    }
}

/// An error behind a guard that does not take its branch does not make the
/// branch run again: the `TLCSet` in it runs as often as without the check, so
/// `TLCGet(1) <= 1` holds, as in TLC (2 distinct states, no error).
#[test]
fn test_should_pass_inference_branch_tlcset_once_on_both_engines() {
    let path = Path::new("test_cases/should_pass/inference_branch_tlcset_once.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
            other => panic!(
                "inference_branch_tlcset_once.tla (inference: {use_inference_engine}) should pass, got: {other:?}"
            ),
        }
    }
}

#[test]
fn test_should_error_tlcget_unset_after_tlcset_on_both_engines() {
    let path = Path::new("test_cases/should_error/inference_init_tlcget_unset_after_tlcset.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::InitError(error, _) => assert!(
                error.to_string().contains("TLCGet(2)"),
                "inference_init_tlcget_unset_after_tlcset.tla (inference: {use_inference_engine}): {error}"
            ),
            other => panic!(
                "inference_init_tlcget_unset_after_tlcset.tla (inference: {use_inference_engine}) must fail evaluating Init, got: {other:?}"
            ),
        }
    }
}

#[test]
fn test_should_pass_effects_seen_in_order_on_both_engines() {
    for (name, states) in [
        ("inference_init_tlcget_after_tlcset", 1),
        ("inference_init_tlcget_counter_operator", 1),
        ("inference_init_tlcget_in_exists", 2),
        ("inference_init_tlcget_two_variables", 4),
        ("inference_init_tlcget_after_disjunct", 2),
        ("inference_next_tlcget_after_primed_tlcset", 3),
        ("inference_next_tlcget_in_if_branch", 3),
        ("inference_init_random_element", 1),
        ("inference_next_random_element", 2),
        ("inference_next_tlcset_in_untaken_if_branch", 2),
        ("inference_next_tlcset_in_untaken_case_branch", 2),
        ("inference_init_tlcset_in_untaken_branch", 2),
        ("inference_next_tlcset_after_primed_guard", 3),
        ("inference_init_tlcset_counted_once", 2),
        ("inference_init_random_element_two_variables", 2),
        ("inference_next_random_element_two_variables", 3),
        ("inference_init_tlcget_in_else_branch", 1),
        ("inference_next_guard_tlcset_counted_once", 2),
    ] {
        let path = format!("test_cases/should_pass/{name}.tla");
        for use_inference_engine in [false, true] {
            let config = CheckerConfig {
                use_inference_engine,
                ..Default::default()
            };
            let result = check_loaded(Path::new(&path), config);
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.states_explored == states),
                "{name}.tla (inference engine: {use_inference_engine}): expected {states} \
                 states, got: {result:?}"
            );
        }
    }
}

#[test]
fn test_should_error_next_error() {
    let path = Path::new("test_cases/should_error/next_error.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::NextError(..)),
        "next_error.tla should produce NextError, got: {:?}",
        result
    );
}

#[test]
fn test_should_error_recursive_fn_out_of_domain() {
    let path = Path::new("test_cases/should_error/recursive_fn_out_of_domain.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::InvariantError(..))
            && format!("{result:?}").contains("not in function domain"),
        "a recursive call outside the function's domain must be an error, got: {result:?}"
    );
}

#[test]
fn test_should_error_string_concat_with_sequence() {
    let path = Path::new("test_cases/should_error/string_concat_with_sequence.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(&result, CheckResult::InvariantError(e, ..) if e.to_string().contains("expected Str")),
        "a string concatenated with a sequence must be an error, as in TLC, got: {result:?}"
    );
}

#[test]
fn test_should_error_sequence_concat_with_string() {
    let path = Path::new("test_cases/should_error/sequence_concat_with_string.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(&result, CheckResult::InvariantError(e, ..) if e.to_string().contains("expected Tuple")),
        "a sequence concatenated with a string must be an error, as in TLC, got: {result:?}"
    );
}

#[test]
fn test_should_error_tail_of_empty_string() {
    let path = Path::new("test_cases/should_error/tail_of_empty_string.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(&result, CheckResult::InvariantError(e, ..) if e.to_string().contains("Tail of empty sequence")),
        "Tail of the empty string must be an error, as in TLC, got: {result:?}"
    );
}

#[test]
fn test_should_error_subseq_start_out_of_domain() {
    let path = Path::new("test_cases/should_error/subseq_start_out_of_domain.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(&result, CheckResult::InvariantError(e, ..) if e.to_string().contains("SubSeq start 0 not in the sequence's domain 1..3")),
        "a SubSeq start outside the domain must be an error, as in TLC, got: {result:?}"
    );
}

#[test]
fn test_should_error_subseq_end_out_of_domain() {
    let path = Path::new("test_cases/should_error/subseq_end_out_of_domain.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(&result, CheckResult::InvariantError(e, ..) if e.to_string().contains("SubSeq end 3 not in the sequence's domain 1..2")),
        "a SubSeq end outside the domain must be an error, as in TLC, got: {result:?}"
    );
}

#[test]
fn test_should_error_invariant_error() {
    let path = Path::new("test_cases/should_error/invariant_error.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InvariantError(..)),
        "invariant_error.tla should produce InvariantError, got: {:?}",
        result
    );
}

#[test]
fn test_should_error_deadlock() {
    let path = Path::new("test_cases/should_error/deadlock.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Deadlock(_, _, _)),
        "deadlock.tla should produce Deadlock, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_pingpong() {
    let path = Path::new("test_cases/should_pass/pingpong.tla");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let spec = parse(&input).expect("failed to parse spec");

    let mut domains = Env::new();
    domains.insert(Arc::from("NumberOfClients"), Value::Int(1));
    domains.insert(Arc::from("NumberOfPings"), Value::Int(1));

    let mut config = CheckerConfig {
        allow_deadlock: true,
        ..Default::default()
    };
    config.spec_path = Some(path.to_path_buf());
    let result = check(&spec, &domains, &config);

    assert!(
        matches!(result, CheckResult::Ok(_)),
        "pingpong.tla should pass, got: {:?}",
        result
    );
}

#[test]
fn test_pingpong_action_labels_not_unnamed() {
    let path = Path::new("test_cases/should_pass/pingpong.tla");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let mut spec = parse(&input).expect("failed to parse spec");

    let mut domains = Env::new();
    domains.insert(Arc::from("NumberOfClients"), Value::Int(2));
    domains.insert(Arc::from("NumberOfPings"), Value::Int(2));

    let not_finished = spec
        .definitions
        .get(&Arc::from("NotFinished") as &str)
        .expect("NotFinished should be defined")
        .clone();
    spec.invariants = vec![(*not_finished.1).clone()];
    spec.invariant_names = vec![Some(Arc::from("NotFinished"))];

    let mut config = CheckerConfig {
        allow_deadlock: true,
        ..Default::default()
    };
    config.spec_path = Some(path.to_path_buf());
    let result = check(&spec, &domains, &config);

    match result {
        CheckResult::InvariantViolation(cex, _stats) => {
            let unnamed_count = cex.actions.iter().filter(|a| a.is_none()).count();
            let named: Vec<_> = cex
                .actions
                .iter()
                .filter_map(|a| a.as_ref().map(|s| s.as_ref()))
                .collect();
            assert!(
                !named.is_empty(),
                "trace should have at least one named action"
            );
            assert_eq!(
                unnamed_count,
                1,
                "only the initial state should have no action label, but got {} unnamed out of {} total; named: {:?}",
                unnamed_count,
                cex.actions.len(),
                named
            );
        }
        other => panic!(
            "pingpong with NotFinished invariant should violate, got: {:?}",
            other
        ),
    }
}

#[test]
fn test_cfg_twophase_auto_load() {
    let path = Path::new("test_cases/official/TwoPhase.tla");
    let cfg_path = Path::new("test_cases/official/TwoPhase.cfg");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let cfg_input = fs::read_to_string(cfg_path).expect("failed to read cfg file");
    let mut spec = parse(&input).expect("failed to parse spec");
    let tlc_cfg = parse_cfg(&cfg_input).expect("failed to parse cfg");

    let mut domains = Env::new();
    let mut config = CheckerConfig {
        allow_deadlock: true,
        ..Default::default()
    };
    config.spec_path = Some(path.to_path_buf());

    apply_config(
        &tlc_cfg,
        &mut spec,
        &mut domains,
        &mut config,
        &[],
        &[],
        false,
    )
    .expect("failed to apply config");

    assert!(
        domains.contains_key(&Arc::from("RM")),
        "RM should be set from cfg"
    );

    let result = check(&spec, &domains, &config);
    match result {
        CheckResult::Ok(stats) => {
            assert_eq!(
                stats.states_explored, 288,
                "3 RMs should produce 288 states"
            );
        }
        other => panic!("TwoPhase with cfg should pass, got: {:?}", other),
    }
}

#[test]
fn test_should_pass_inline_disjunction() {
    let path = Path::new("test_cases/should_pass/inline_disjunction.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "inline_disjunction.tla should pass, got: {result:?}",
    );
}

#[test]
fn test_should_pass_specification_directive() {
    let path = Path::new("test_cases/should_pass/specification_directive.tla");
    let cfg_path = Path::new("test_cases/should_pass/specification_directive.cfg");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let cfg_input = fs::read_to_string(cfg_path).expect("failed to read cfg file");
    let mut spec = parse(&input).expect("failed to parse spec");
    let tlc_cfg = parse_cfg(&cfg_input).expect("failed to parse cfg");

    let mut domains = Env::new();
    let mut config = CheckerConfig {
        spec_path: Some(path.to_path_buf()),
        ..Default::default()
    };

    apply_config(
        &tlc_cfg,
        &mut spec,
        &mut domains,
        &mut config,
        &[],
        &[],
        false,
    )
    .expect("failed to apply config");

    let result = check(&spec, &domains, &config);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "specification_directive.tla with SPECIFICATION directive should pass, got: {result:?}",
    );
}

#[test]
fn test_should_pass_specification_directive_multi_var() {
    let path = Path::new("test_cases/should_pass/specification_directive_multi_var.tla");
    let cfg_path = Path::new("test_cases/should_pass/specification_directive_multi_var.cfg");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let cfg_input = fs::read_to_string(cfg_path).expect("failed to read cfg file");
    let mut spec = parse(&input).expect("failed to parse spec");
    let tlc_cfg = parse_cfg(&cfg_input).expect("failed to parse cfg");

    let mut domains = Env::new();
    let mut config = CheckerConfig {
        spec_path: Some(path.to_path_buf()),
        ..Default::default()
    };

    apply_config(
        &tlc_cfg,
        &mut spec,
        &mut domains,
        &mut config,
        &[],
        &[],
        false,
    )
    .expect("failed to apply config");

    let result = check(&spec, &domains, &config);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "specification_directive_multi_var.tla with SPECIFICATION directive should pass, got: {result:?}",
    );
    if let CheckResult::Ok(stats) = &result {
        assert_eq!(stats.states_explored, 4);
        assert_eq!(stats.transitions, 8);
    }
}

#[test]
fn test_cfg_cli_constant_overrides_cfg() {
    let path = Path::new("test_cases/official/TwoPhase.tla");
    let cfg_input = "CONSTANT RM = {rm1, rm2, rm3}\nINIT TPInit\nNEXT TPNext\nINVARIANT TPTypeOK";
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let mut spec = parse(&input).expect("failed to parse spec");
    let tlc_cfg = parse_cfg(cfg_input).expect("failed to parse cfg");

    let mut rm_set = BTreeSet::new();
    rm_set.insert(Value::Str("r1".into()));
    rm_set.insert(Value::Str("r2".into()));
    let cli_constants = vec![(Arc::from("RM"), Value::set(rm_set))];

    let mut domains = Env::new();
    let mut config = CheckerConfig {
        allow_deadlock: true,
        ..Default::default()
    };
    config.spec_path = Some(path.to_path_buf());

    apply_config(
        &tlc_cfg,
        &mut spec,
        &mut domains,
        &mut config,
        &cli_constants,
        &[],
        false,
    )
    .expect("failed to apply config");

    for (name, val) in &cli_constants {
        domains.insert(name.clone(), val.clone());
    }

    let result = check(&spec, &domains, &config);
    match result {
        CheckResult::Ok(stats) => {
            assert_eq!(stats.states_explored, 56, "2 RMs should produce 56 states");
        }
        other => panic!("TwoPhase with CLI override should pass, got: {:?}", other),
    }
}

#[test]
fn test_should_error_extends_missing_module() {
    let path = Path::new("test_cases/should_error/extends_missing_module.tla");
    let result = check_spec_file(path);
    match result {
        CheckResult::PrepareError(PrepareSpecError::InstanceError(e)) => {
            let msg = format!("{:?}", e);
            assert!(
                msg.contains("NotThere"),
                "error should mention missing module name, got: {}",
                msg
            );
        }
        other => panic!(
            "extends_missing_module.tla should produce PrepareSpecError::InstanceError, got: {:?}",
            other
        ),
    }
}

#[test]
fn test_should_pass_extends_file_module() {
    let path = Path::new("test_cases/should_pass/extends_file_module/extends_file_module.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "extends_file_module.tla should pass, got: {:?}",
        result
    );
}

/// A TLA+ identifier may begin with `_` as long as it contains a letter
/// (`__n`, `__p`). The lexer must read such a name as one identifier, not as the
/// standalone `_` placeholder token followed by an identifier — while still
/// treating a lone `_` and the `[A]_v` / `<<A>>_v` subscripts as `_` tokens.
#[test]
fn test_should_pass_underscore_identifiers() {
    let path = Path::new("test_cases/should_pass/underscore_identifiers.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "leading-underscore identifiers must lex as identifiers, got: {:?}",
        result
    );
}

/// A concrete spec that refines an abstract counter through
/// `A == INSTANCE AbsCounter WITH ac <- x` must pass `--check-refinement A`: the
/// `Begin` step leaves the abstract image unchanged (a stutter) and the `Commit`
/// step is an abstract `ANext` step (`ac' = ac + 1`).
#[test]
fn test_refinement_counter_passes() {
    let path = Path::new("test_cases/should_pass/refinement_counter/refinement_counter.tla");
    let config = CheckerConfig {
        allow_deadlock: true,
        check_refinement: Some("A".into()),
        ..Default::default()
    };
    assert!(
        matches!(
            check_spec_file_with_config(path, config),
            CheckResult::Ok(_)
        ),
        "refinement_counter must refine AbsCounter"
    );
}

/// A concrete step that moves the abstract image by two (`x' = x + 2`) is neither
/// an abstract `ANext` step (`ac' = ac + 1`) nor a stutter, so
/// `--check-refinement A` must report a refinement violation.
#[test]
fn test_refinement_broken_violates() {
    let path = Path::new("test_cases/should_violate/refinement_broken/refinement_broken.tla");
    let config = CheckerConfig {
        allow_deadlock: true,
        check_refinement: Some("A".into()),
        ..Default::default()
    };
    assert!(
        matches!(
            check_spec_file_with_config(path, config),
            CheckResult::RefinementViolation(..)
        ),
        "refinement_broken must be caught as a refinement violation"
    );
}

/// An abstract variable omitted from `WITH` takes TLA+'s implicit same-name
/// substitution (`q <- q`), and a stutter must hold the *whole* abstract image
/// fixed. A concrete step that changes such an implicitly-mapped variable while
/// the explicitly-mapped one stays put is not a stutter, and the abstract `Next`
/// rejects it — so it must be a refinement violation, not a false accept.
#[test]
fn test_refinement_implicit_var_violates() {
    let path =
        Path::new("test_cases/should_violate/refinement_implicit_var/refinement_implicit_var.tla");
    let config = CheckerConfig {
        allow_deadlock: true,
        check_refinement: Some("A".into()),
        ..Default::default()
    };
    assert!(
        matches!(
            check_spec_file_with_config(path, config),
            CheckResult::RefinementViolation(..)
        ),
        "a change to an implicitly-mapped abstract variable must not be a stutter"
    );
}

/// The abstract variable `y` is declared in a module the abstract module extends,
/// so the refinement mapping must include it: a step moving `x` by two is not an
/// abstract step (TLC: the action property `[][Next]_y` of the abstract module is
/// violated after 2 states).
#[test]
fn test_refinement_extended_var_violates() {
    let path =
        Path::new("test_cases/should_violate/refinement_extended_var/refinement_extended_var.tla");
    let config = CheckerConfig {
        allow_deadlock: true,
        check_refinement: Some("A".into()),
        ..Default::default()
    };
    assert!(
        matches!(
            check_spec_file_with_config(path, config),
            CheckResult::RefinementViolation(..)
        ),
        "an abstract variable from an extended module must be part of the refinement mapping"
    );
}

/// Refinement checking runs on the (possibly symmetry-reduced) reachable graph,
/// so combining it with `--symmetry` could hide a refinement violation on a
/// pruned symmetric sibling — a false pass for a verification tool. The two must
/// be rejected as a configuration error rather than silently checked together.
#[test]
fn test_refinement_rejects_symmetry_combo() {
    let path = Path::new("test_cases/should_pass/refinement_counter/refinement_counter.tla");
    let config = CheckerConfig {
        allow_deadlock: true,
        check_refinement: Some("A".into()),
        symmetric_constants: vec!["Foo".into()],
        ..Default::default()
    };
    assert!(
        matches!(
            check_spec_file_with_config(path, config),
            CheckResult::PrepareError(PrepareSpecError::RefinementConfigError(_))
        ),
        "--check-refinement combined with --symmetry must be rejected"
    );
}

#[test]
fn test_should_pass_extends_transitive() {
    let path = Path::new("test_cases/should_pass/extends_transitive/extends_transitive.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "extends_transitive.tla should pass, got: {:?}",
        result
    );
}

/// Variables declared in extended modules, including one reached along two
/// `EXTENDS` paths, are state variables of the root spec (TLC: 10 distinct states,
/// `Done` holds).
#[test]
fn test_should_pass_extends_variables() {
    let path = Path::new("test_cases/should_pass/extends_variables/extends_variables.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 10),
        other => panic!("extends_variables.tla should pass, got: {other:?}"),
    }
}

/// A cfg's SPECIFICATION, INVARIANT and PROPERTY may name definitions of an
/// extended module (TLC: 4 distinct states, `Reach` holds under `WF_x(Inc)`).
#[test]
fn test_should_pass_extends_cfg_names() {
    let path = Path::new("test_cases/should_pass/extends_cfg_names/extends_cfg_names.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => {
            assert_eq!(stats.states_explored, 4);
            assert_eq!(stats.properties_checked, ["Reach".into()]);
        }
        other => panic!("extends_cfg_names.tla should pass, got: {other:?}"),
    }
}

/// `UNCHANGED` and a `[][Next]_v` / `WF_v` subscript over a tuple whose items are
/// themselves defined tuples (`tvars == <<vars, l>>`) leave every variable inside
/// unchanged (TLC: 4 distinct states, `Finished` holds).
#[test]
fn test_should_pass_nested_unchanged() {
    let path = Path::new("test_cases/should_pass/nested_unchanged.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4),
        other => panic!("nested_unchanged.tla should pass, got: {other:?}"),
    }
}

/// A cfg `VIEW` makes states with the same view one state: `aux` counts steps but
/// is projected away (TLC: 4 distinct states).
#[test]
fn test_should_pass_view_projection() {
    let path = Path::new("test_cases/should_pass/view_projection.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4),
        other => panic!("view_projection.tla should pass, got: {other:?}"),
    }
}

/// Under `SYMMETRY` a `VIEW` is minimized over the renamings of a state, so the
/// states `seen = a` and `seen = b` with the same `log`, whose views are renamings of
/// each other, are one state (TLC: 4 distinct states; 5 without SYMMETRY).
#[test]
fn test_should_pass_view_symmetry() {
    let path = Path::new("test_cases/should_pass/view_symmetry.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4),
        other => panic!("view_symmetry.tla should pass, got: {other:?}"),
    }
}

/// With `SYMMETRY`, a state whose view is a renaming of one found is left out, whatever the
/// other variables are (TLC keeps 18 states, and 10 with the two variable names
/// exchanged) (#628).
#[test]
fn test_should_pass_view_symmetry_renamed() {
    let path = Path::new("test_cases/should_pass/view_symmetry_renamed.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 10),
        other => panic!("view_symmetry_renamed.tla should pass, got: {other:?}"),
    }
}

/// Liveness under a `VIEW` that merges states has the verdict of the specification without
/// it, on both engines, and a warning when the states do not fit the limit (#437).
#[test]
fn test_liveness_under_a_view_is_checked_on_all_states() {
    use tla_checker::checker::LivenessEngine;
    for engine in [LivenessEngine::Tableau, LivenessEngine::Legacy] {
        for (spec, holds) in [
            ("should_pass/view_liveness_holds", true),
            ("should_pass/view_liveness_reached", true),
            ("should_violate/view_liveness_violated", false),
            ("should_violate/view_liveness_initial", false),
        ] {
            let path = format!("test_cases/{spec}.tla");
            let run = |max_states: Option<usize>| {
                let config = CheckerConfig {
                    liveness_engine: engine,
                    max_states,
                    ..Default::default()
                };
                check_loaded(Path::new(&path), config)
            };
            match (run(None), holds) {
                (CheckResult::Ok(_), true) | (CheckResult::LivenessViolation(..), false) => {}
                (other, _) => panic!("{spec} on {engine:?}, got: {other:?}"),
            }
            assert!(tla_checker::eval::run_warnings().is_empty(), "{spec}");
            run(Some(1));
            let warnings = tla_checker::eval::run_warnings();
            let is_limited = warnings.iter().any(|w| w.contains("states the VIEW keeps"));
            assert_eq!(
                is_limited,
                spec.ends_with("initial"),
                "{spec}: {warnings:?}"
            );
        }
    }
}

/// The check on all the states stops before a variable that the `VIEW` hides fills the
/// memory: at a number of states, at the size of their values or at `--max-depth`.
#[test]
fn test_liveness_under_a_view_stops_at_its_limits() {
    let run = |max_states: Option<usize>, max_depth: Option<usize>| {
        let config = CheckerConfig {
            max_states,
            max_depth,
            ..Default::default()
        };
        let path = Path::new("test_cases/should_pass/view_liveness_history.tla");
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4),
            other => panic!("expected the states kept to be checked, got: {other:?}"),
        }
        tla_checker::eval::run_warnings().join(" ")
    };
    assert!(run(Some(1_000), None).contains("more than 1000 states"));
    assert!(run(None, None).contains("their values take more than 150 MB"));
    assert!(run(None, Some(100)).contains("states deeper than 100"));
}

/// The memory it takes counts the length of a string, the states outside a `CONSTRAINT`, the
/// nodes of small records and sets, and the successors of one state while they are produced,
/// one of those that are equal.
#[test]
fn test_liveness_under_a_view_counts_what_it_holds() {
    for (name, init, step, constraint) in [
        ("Text", "h = \"a\"", "h' = h \\o h", "TRUE"),
        ("Outside", "h = 1", "h' \\in 1..1000", "h = 1"),
        (
            "Records",
            "h = <<>>",
            "h' = [i \\in 1..160 |-> [a |-> n + i]]",
            "TRUE",
        ),
        ("Wide", "h = 0", "h' \\in 1..(3000 * n)", "TRUE"),
        (
            "Register",
            "h = 0",
            "TLCSet(1, n) /\\ h' \\in 1..(3000 * n)",
            "TRUE",
        ),
        (
            "Shared",
            "h = <<>>",
            "h' = Append(h, [i \\in 1..3000 |-> i + n])\n   \
             /\\ \\E Q \\in SUBSET (1..9) : x' = (x + 1) % 4",
            "TRUE",
        ),
    ] {
        let dir = std::env::temp_dir().join(format!("tla-view-{}-{name}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a folder for the spec");
        let path = dir.join(format!("{name}.tla"));
        let text = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x, n, h\n\
             Init == x = 0 /\\ n = 1 /\\ {init}\n\
             Next == x' = (x + 1) % 4 /\\ n' = n + 1 /\\ {step}\n\
             Spec == Init /\\ [][Next]_<<x, n, h>> /\\ WF_<<x, n, h>>(Next)\n\
             V == x\nC == {constraint}\nProp == []<>(x = 3)\n====\n"
        );
        std::fs::write(&path, text).expect("the spec is written");
        std::fs::write(
            path.with_extension("cfg"),
            "SPECIFICATION Spec\nVIEW V\nCONSTRAINT C\nPROPERTY Prop\n",
        )
        .expect("the cfg is written");
        let config = CheckerConfig {
            max_states: Some(1_000_000),
            max_depth: None,
            ..Default::default()
        };
        let result = check_loaded(&path, config);
        std::fs::remove_dir_all(&dir).expect("the folder is removed");
        assert!(matches!(result, CheckResult::Ok(_)), "{name}: {result:?}");
        let warnings = tla_checker::eval::run_warnings().join(" ");
        assert!(
            warnings.contains("their values take more than 150 MB"),
            "{name}: {warnings}"
        );
    }
}

/// What the first search holds is no reason to stop the second one: the states outside a
/// `CONSTRAINT`, and the successors of one state, also those that are equal.
#[test]
fn test_liveness_under_a_view_may_hold_what_the_first_search_does() {
    for (name, step, constraint) in [
        (
            "Outside",
            "\\/ x < 600 /\\ x' = x + 1 /\\ UNCHANGED <<y, h>>\n\
             \\/ y = 0 /\\ x < 600 /\\ UNCHANGED <<x, y>>\n   \
             /\\ \\E i \\in 1..400 : h' = <<[a |-> i, b |-> <<i, x>>, c |-> [d |-> i]]>>\n\
             \\/ x = 600 /\\ x' = 0 /\\ y' = 1 - y /\\ UNCHANGED h",
            "h = <<>>",
        ),
        (
            "Equal",
            "\\/ x = 0 /\\ x' = 1 /\\ UNCHANGED y\n   \
             /\\ \\E Q \\in SUBSET (1..13) : h' = [i \\in 1..400 |-> IF Q = {} THEN 1 ELSE 2]\n\
             \\/ x = 1 /\\ x' = 0 /\\ y' = 1 - y /\\ UNCHANGED h",
            "TRUE",
        ),
    ] {
        let dir = std::env::temp_dir().join(format!("tla-held-{}-{name}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a folder for the spec");
        let path = dir.join(format!("{name}.tla"));
        let text = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences\nVARIABLES x, y, h\n\
             Init == x = 0 /\\ y = 0 /\\ h = <<>>\nNext ==\n{step}\n\
             Move == Next /\\ x' # x\n\
             Spec == Init /\\ [][Next]_<<x, y, h>> /\\ WF_<<x, y, h>>(Move)\n\
             V == <<x, h>>\nC == {constraint}\nProp == []<>(y = 1)\n====\n"
        );
        std::fs::write(&path, text).expect("the spec is written");
        std::fs::write(
            path.with_extension("cfg"),
            "SPECIFICATION Spec\nVIEW V\nCONSTRAINT C\nPROPERTY Prop\n",
        )
        .expect("the cfg is written");
        let config = CheckerConfig {
            max_depth: None,
            ..Default::default()
        };
        let result = check_loaded(&path, config);
        std::fs::remove_dir_all(&dir).expect("the folder is removed");
        assert!(matches!(result, CheckResult::Ok(_)), "{name}: {result:?}");
        assert!(tla_checker::eval::run_warnings().is_empty(), "{name}");
    }
}

/// The check on all the states starts from the `TLCSet` registers of the first search's
/// start, and a failing `Next` in a state that the `VIEW` leaves out is named, and so is a
/// failing `CONSTRAINT` on a successor that equals an earlier one of the same state.
#[test]
fn test_liveness_under_a_view_repeats_the_search() {
    match check_spec_file(Path::new(
        "test_cases/should_violate/view_liveness_register.tla",
    )) {
        CheckResult::LivenessViolation(..) => {}
        other => panic!("expected a liveness violation, got: {other:?}"),
    }
    for (spec, failure) in [
        ("view_liveness_hidden_error", "key 2 not in function domain"),
        (
            "view_liveness_repeated_error",
            "Assertion failed: \"second\"",
        ),
    ] {
        let path = format!("test_cases/should_pass/{spec}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(_) => {}
            other => panic!("{spec}: expected the states kept to be checked, got: {other:?}"),
        }
        let warnings = tla_checker::eval::run_warnings().join(" ");
        let warned = warnings.contains(&format!("fails with \"{failure}\""));
        assert!(warned, "{spec}: {warnings}");
    }
}

/// Two actions TLC cannot evaluate and TLA+ gives a meaning: a primed equality is the
/// equality of the primed variable (#583), and a conjunct may read what a later one
/// assigns (#549).
#[test]
fn test_should_pass_assignments_tlc_does_not_find() {
    for (spec, distinct) in [
        ("primed_equality_assigns", 2),
        ("prime_read_before_assigned", 3),
    ] {
        let path = format!("test_cases/should_pass/{spec}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, distinct, "{spec}"),
            other => panic!("{spec} should pass, got: {other:?}"),
        }
    }
}

/// Under `SYMMETRY` two states are one when a renaming maps one to the other, even
/// when variables are linked through the renamed elements: a function on the set
/// together with one of its elements (#525, TLC: 6 distinct states) and a function
/// from the set to itself (#406, TLC: 9 distinct states).
#[test]
fn test_should_pass_symmetry_linked_variables() {
    for (spec, distinct) in [
        (
            "test_cases/should_pass/symmetry_function_and_element.tla",
            6,
        ),
        ("test_cases/should_pass/symmetry_function_to_itself.tla", 9),
    ] {
        match check_spec_file(Path::new(spec)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, distinct, "{spec}"),
            other => panic!("{spec} should pass, got: {other:?}"),
        }
    }
}

/// A non-junction token at or left of a junction list's bullet ends the list, which
/// is then one operand of the expression it starts (`/\ a /\ b => c` is
/// `(a /\ b) => c`), including inside a quantifier body and after an item holding a
/// quantifier, `IF` or `LET` (TLC: every invariant holds).
#[test]
fn test_should_pass_bullet_implication() {
    let path = Path::new("test_cases/should_pass/bullet_implication.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("bullet_implication.tla should pass, got: {other:?}"),
    }
}

/// openraft's `LogMatching` shape: the guard list before `=>` at the bullet column
/// is the antecedent, so empty logs satisfy it (TLC: 9 distinct states, holds).
#[test]
fn test_should_pass_log_matching() {
    let path = Path::new("test_cases/should_pass/log_matching.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 9),
        other => panic!("log_matching.tla should pass, got: {other:?}"),
    }
}

#[test]
fn test_should_pass_infix_operator_argument() {
    let path =
        Path::new("test_cases/should_pass/infix_operator_argument/infix_operator_argument.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
            other => panic!(
                "infix_operator_argument.tla (inference: {use_inference_engine}) should pass, got: {other:?}"
            ),
        }
    }
}

#[test]
fn test_should_pass_infix_operator_parameter() {
    let path =
        Path::new("test_cases/should_pass/infix_operator_parameter/infix_operator_parameter.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
            other => panic!(
                "infix_operator_parameter.tla (inference: {use_inference_engine}) should pass, got: {other:?}"
            ),
        }
    }
}

/// Operators passed as arguments to operators — by name, as a `LAMBDA`, from a
/// `LET`, through another operator's parameter, with two parameters, and to an
/// operator of an extended module that the parser does not inline — are substituted
/// where they are called, including an action in `Next` (TLC: 4 distinct states).
#[test]
fn test_should_pass_operator_arguments() {
    let path = Path::new("test_cases/should_pass/operator_arguments/operator_arguments.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4),
            other => panic!(
                "operator_arguments.tla (inference: {use_inference_engine}) should pass, got: {other:?}"
            ),
        }
    }
}

/// Calls inlined by the parser keep their arguments' meaning: a call-site name that
/// is also a parameter name is not captured, by a value or by a `LAMBDA`'s free
/// variable; an operator passed on through an extended module, a `LET`-defined
/// operator and an `INSTANCE` operator are substituted where they are called. TLC's
/// state counts, under both engines.
#[test]
fn test_should_pass_operator_argument_edge_cases() {
    for (name, states) in [
        ("call_capture", 1),
        ("extended_next", 3),
        ("let_next", 3),
        ("instance_argument", 1),
    ] {
        let owned = format!("test_cases/should_pass/operator_arguments/{name}.tla");
        for use_inference_engine in [false, true] {
            let config = CheckerConfig {
                use_inference_engine,
                allow_deadlock: true,
                ..Default::default()
            };
            match check_loaded(Path::new(&owned), config) {
                CheckResult::Ok(stats) => assert_eq!(stats.states_explored, states, "{name}"),
                other => {
                    panic!("{name} (inference: {use_inference_engine}) should pass, got: {other:?}")
                }
            }
        }
    }
}

/// Escaped quotes and backslashes in string literals, including a nested-JSON trace
/// value, and `STRING` in a type invariant (TLC: 3 distinct states, both hold).
#[test]
fn test_should_pass_strings() {
    let path = Path::new("test_cases/should_pass/strings.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("strings.tla should pass, got: {other:?}"),
    }
}

#[test]
fn test_should_pass_string_sequence_operators() {
    let path = Path::new("test_cases/should_pass/string_sequence_operators.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("Len, \\o, SubSeq and Tail must accept strings, got: {other:?}"),
    }
}

#[test]
fn test_should_pass_extends_override() {
    let path = Path::new("test_cases/should_pass/extends_override/extends_override.tla");
    let result = check_spec_file_allow_deadlock(path);
    match &result {
        CheckResult::Ok(stats) => {
            assert_eq!(
                stats.states_explored, 4,
                "spec Limit=3 should produce 4 states (0,1,2,3)"
            );
        }
        other => panic!("extends_override.tla should pass, got: {:?}", other),
    }
}

#[test]
fn test_should_pass_extends_multiple() {
    let path = Path::new("test_cases/should_pass/extends_multiple/extends_multiple.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "extends_multiple.tla should pass, got: {:?}",
        result
    );
}

/// An unnamed `INSTANCE` in an extended module, `LOCAL` or not, brings the
/// instanced module's definitions into it (TLC: 3 distinct states, `InvEven` holds).
#[test]
fn test_should_pass_instance_in_extended_module() {
    let path = Path::new(
        "test_cases/should_pass/instance_in_extended_module/instance_in_extended_module.tla",
    );
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("instance_in_extended_module.tla should pass, got: {other:?}"),
    }
}

/// The root's unnamed `INSTANCE M WITH ...` imports M's definitions with the
/// substitutions applied, so the cfg can name them, and `Nat` from M's
/// `LOCAL INSTANCE Naturals` is defined (TLC: 4 distinct states, `Bounded` holds).
#[test]
fn test_should_pass_instance_with_substitution() {
    let path = Path::new(
        "test_cases/should_pass/instance_with_substitution/instance_with_substitution.tla",
    );
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4),
        other => panic!("instance_with_substitution.tla should pass, got: {other:?}"),
    }
}

/// An unnamed `INSTANCE` of a module that cannot be found is skipped with a
/// warning, as on the root's `INSTANCE` before: TLC finds modules it bundles
/// (`Reals`, ...) that tla-rs does not, so it is not an error.
#[test]
fn test_should_pass_instance_module_missing() {
    let path =
        Path::new("test_cases/should_pass/instance_module_missing/instance_module_missing.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
        other => panic!("instance_module_missing.tla should pass, got: {other:?}"),
    }
}

/// Each instanced module keeps its own scope (TLC: 1 distinct state, every
/// invariant holds): a definition of the instancing module does not replace one
/// the instanced module calls, a `LOCAL INSTANCE` in an extended module does not
/// replace a sibling's definition, and parameters, operator arguments, `WITH`
/// targets, implicit substitutions, recursion and nested `WITH` still resolve.
#[test]
fn test_should_pass_instance_scoping() {
    let path = Path::new("test_cases/should_pass/instance_scoping/instance_scoping.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
        other => panic!("instance_scoping.tla should pass, got: {other:?}"),
    }
}

/// A named instance of a module includes what the module extends and instances,
/// with its `WITH` substitution reaching an extended variable, and keeps its scope
/// against the root's `Foo` (TLC: 3 distinct states, every invariant holds).
#[test]
fn test_should_pass_named_instance_extends() {
    let path =
        Path::new("test_cases/should_pass/named_instance_extends/named_instance_extends.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("named_instance_extends.tla should pass, got: {other:?}"),
    }
}

/// A named instance declared in an extended module resolves in that module's
/// definitions and in the root's (TLC: 3 distinct states, both invariants hold).
#[test]
fn test_should_pass_named_instance_in_extended_module() {
    let path = Path::new(
        "test_cases/should_pass/named_instance_in_extended_module/named_instance_in_extended_module.tla",
    );
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("named_instance_in_extended_module.tla should pass, got: {other:?}"),
    }
}

/// Top-level function definitions, recursive over `Nat` and of two arguments;
/// constructors with several bound variables, `a, b \in S` and tuple binders;
/// application and `EXCEPT` with several arguments; primed applications, a
/// function over `Nat` passed to an operator, a deep recursion; and a
/// parenthesized product as a component of a product (TLC: 3 distinct states,
/// every invariant holds).
#[test]
fn test_should_pass_function_syntax() {
    let path = Path::new("test_cases/should_pass/function_syntax/function_syntax.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("function_syntax.tla should pass, got: {other:?}"),
    }
}

/// A function definition of an instanced module applied through the instance,
/// named and parameterized, a function definition named like an invariant, and
/// a recursive `LET` function in an action (TLC: 3 distinct states).
#[test]
fn test_should_pass_function_instance() {
    let path = Path::new("test_cases/should_pass/function_instance/function_instance.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("function_instance.tla should pass, got: {other:?}"),
    }
}

/// A named instance declared in an instanced module: one per instance of that
/// module, with the outer `WITH` applied to its own and inherited where it
/// substitutes implicitly, and found through an unnamed `INSTANCE` too (TLC: 3
/// distinct states, every invariant holds).
#[test]
fn test_should_pass_nested_named_instance() {
    let path = Path::new("test_cases/should_pass/nested_named_instance/nested_named_instance.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("nested_named_instance.tla should pass, got: {other:?}"),
    }
}

/// Each unnamed instantiation of a module has its own nested instance (one in
/// the root, one `LOCAL` in an extended module, with different `WITH`), and an
/// implicit substitution two levels down refers to the definition of the module
/// in between, not to a substitution of the root; a nested `WITH` that calls an
/// operator of the module declaring it calls that one, not the nested module's
/// operator of the same name, also through `IH!J!Val` (TLC: 3 distinct states).
#[test]
fn test_should_pass_nested_instance_scoping() {
    let path =
        Path::new("test_cases/should_pass/nested_instance_scoping/nested_instance_scoping.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("nested_instance_scoping.tla should pass, got: {other:?}"),
    }
}

/// Three levels of instances, each module getting its variable and constant
/// through `EXTENDS`, with a `WITH` calling an operator the leaf also defines and
/// an implicit substitution of a constant at every level: unnamed at the top
/// (`UNN_EEE`) and named throughout, read as `I!K!J!Val3` too (`NNN_EEE`) (TLC:
/// 3 distinct states each, every invariant holds).
#[test]
fn test_should_pass_nested_instance_levels() {
    for name in ["UNN_EEE", "NNN_EEE"] {
        let path = format!("test_cases/should_pass/{name}/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3, "{name}"),
            other => panic!("{name}.tla should pass, got: {other:?}"),
        }
    }
}

/// A nested instance's constant implicitly substituted by an operator the
/// enclosing module defines reads that operator, not the root's constant of the
/// same name, and a nested `WITH` reaching two levels deeper (`K!L!Val`) resolves
/// (TLC: 2 distinct states, both invariants hold).
#[test]
fn test_should_pass_nested_instance_definitions() {
    let path = Path::new(
        "test_cases/should_pass/nested_instance_definitions/nested_instance_definitions.tla",
    );
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        other => panic!("nested_instance_definitions.tla should pass, got: {other:?}"),
    }
}

/// Nested instances under unnamed `INSTANCE`s: a path through an instance the
/// nested module gets by `EXTENDS`, two unnamed copies of one module in the root and in an instanced
/// module, and a definition imported by an unnamed `INSTANCE` passed in a `WITH`
/// to a module that imports one of the same name (TLC: 1 distinct state each).
#[test]
fn test_should_pass_unnamed_instance_scopes() {
    for name in [
        "nested_instance_extended_path",
        "nested_instance_copies",
        "instance_with_imported_name",
    ] {
        let path = format!("test_cases/should_pass/{name}/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1, "{name}"),
            other => panic!("{name}.tla should pass, got: {other:?}"),
        }
    }
}

/// An operator of an instanced module reached through a name, here a leaf's
/// constant implicitly substituted by it, is not replaced by a root constant of
/// the same name: in an invariant, in an action and liveness property, and three
/// levels down (`NNU_EEE_def`) (TLC: 2, 2 and 3 distinct states).
#[test]
fn test_should_pass_instance_shadowed_definition() {
    for (name, states) in [
        ("instance_shadowed_definition", 2),
        ("instance_shadowed_definition_action", 2),
        ("instance_shadowed_definition_param", 2),
        ("NNU_EEE_def", 3),
    ] {
        let path = format!("test_cases/should_pass/{name}/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, states, "{name}"),
            other => panic!("{name}.tla should pass, got: {other:?}"),
        }
    }
}

#[test]
fn test_should_pass_instance_with_caller_definition() {
    let path = "test_cases/should_pass/instance_with_caller_definition/instance_with_caller_definition.tla";
    match check_spec_file(Path::new(path)) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        other => panic!("instance_with_caller_definition.tla should pass, got: {other:?}"),
    }
}

#[test]
fn test_should_pass_let_instance_on_both_engines() {
    let path = Path::new("test_cases/should_pass/let_instance/let_instance.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4),
            other => panic!(
                "let_instance.tla (inference: {use_inference_engine}) should pass, got: {other:?}"
            ),
        }
    }
}

#[test]
fn test_should_pass_let_instance_modules_on_both_engines() {
    let path = Path::new("test_cases/should_pass/let_instance_modules/let_instance_modules.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
            other => panic!(
                "let_instance_modules.tla (inference: {use_inference_engine}) should pass, got: {other:?}"
            ),
        }
    }
}

#[test]
fn test_should_error_let_instance_unknown_operator_on_both_engines() {
    let path = Path::new(
        "test_cases/should_error/let_instance_unknown_operator/let_instance_unknown_operator.tla",
    );
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        let result = format!("{:?}", check_loaded(path, config));
        assert!(
            result.contains("operator Nope not found in instance M\"")
                || result.contains("operator Nope not found in instance M)"),
            "inference: {use_inference_engine}: {result}"
        );
    }
}

#[test]
fn test_should_pass_instance_unchanged() {
    let path = "test_cases/should_pass/instance_unchanged/instance_unchanged.tla";
    match check_spec_file(Path::new(path)) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("instance_unchanged.tla should pass, got: {other:?}"),
    }
}

#[test]
fn test_should_pass_unchanged_expression() {
    let path = "test_cases/should_pass/unchanged_expression/unchanged_expression.tla";
    match check_spec_file(Path::new(path)) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("unchanged_expression.tla should pass, got: {other:?}"),
    }
}

#[test]
fn test_should_pass_instance_substitution_capture() {
    let path =
        "test_cases/should_pass/instance_substitution_capture/instance_substitution_capture.tla";
    match check_spec_file(Path::new(path)) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
        other => panic!("instance_substitution_capture.tla should pass, got: {other:?}"),
    }
}

#[test]
fn test_should_pass_prime_parameters() {
    let path = Path::new("test_cases/should_pass/prime_parameters/prime_parameters.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4),
        other => panic!("prime_parameters.tla should pass, got: {other:?}"),
    }
}

#[test]
fn test_should_pass_operator_substitution() {
    let path = Path::new("test_cases/should_pass/operator_substitution/operator_substitution.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 5),
        other => panic!("operator_substitution.tla should pass, got: {other:?}"),
    }
}

#[test]
fn test_should_pass_operator_substitution_scope() {
    let path = Path::new(
        "test_cases/should_pass/operator_substitution_scope/operator_substitution_scope.tla",
    );
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("operator_substitution_scope.tla should pass, got: {other:?}"),
    }
}

#[test]
fn test_should_pass_operator_substitution_fairness() {
    let path = Path::new(
        "test_cases/should_pass/operator_substitution_fairness/operator_substitution_fairness.tla",
    );
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4),
        other => panic!("operator_substitution_fairness.tla should pass, got: {other:?}"),
    }
}

/// cfg substitutions scoped to a module (`Op <- [M] Def`, `Op = [M] value`)
/// replace the definition of `Op` that `M` sees wherever it is used, `I!Op` of
/// a copy `M` holds included, and leave a definition of the same name elsewhere
/// alone, as TLC does (#519). `L!Op` through a `LET L == INSTANCE` keeps the
/// written `Op` when it takes no arguments and is not a literal, and a literal
/// takes the value given to the module that writes it, while the uses inside
/// the module and `L!Op(args)` are replaced. Of two directives replacing the
/// same definition, a `<-` wins over a `=`, then the one scoped to the module
/// TLC processes last, then the last in the cfg; a module reaching a replaced
/// copy and the definition it copies sees the copy's. A substitution without a
/// module replaces the uses of a definition but not `I!Op` of an instance,
/// which shows a scoped one beside it. A cfg directive naming the definition
/// itself keeps its own body, and a value for a built-in operator is ignored.
/// The state counts are TLC's.
#[test]
fn test_should_pass_module_scoped_substitutions() {
    for (name, states) in [
        ("module_scoped_substitution", 3),
        ("module_scoped_instanced", 18),
        ("module_scoped_extended_chain", 9),
        ("module_scoped_instance_copy", 6),
        ("module_scoped_value", 6),
        ("module_scoped_builtin", 1),
        ("module_scoped_beside_unscoped", 18),
        ("module_scoped_held_copy", 24),
        ("module_scoped_held_copy_value", 3),
        ("module_scoped_named_directive", 4),
        ("module_scoped_builtin_value", 1),
        ("module_scoped_standard_module", 1),
        ("module_scoped_substituted_constant", 1),
        ("module_scoped_nested_copy", 16),
        ("module_scoped_let_instance", 48),
        ("module_scoped_let_instance_value", 12),
        ("module_scoped_own_copy", 1),
        ("module_scoped_let_held_literal", 1),
        ("module_scoped_let_chain_literal", 1),
        ("module_scoped_let_extended_literal", 1),
        ("module_scoped_module_order", 1),
        ("module_scoped_precedence", 1),
        ("module_scoped_beside_unscoped_value", 1),
        ("module_scoped_nearest_copy", 1),
        ("operator_substitution_instance_access", 1),
        ("module_scoped_let_beside_unscoped", 1),
    ] {
        let path = format!("test_cases/should_pass/{name}/{name}.tla");
        let result = check_spec_file(Path::new(&path));
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == states),
            "{name}.tla: expected TLC's {states} states, got: {result:?}"
        );
    }
}

/// A substitution scoped to a module the spec does not have, or naming an
/// operator that module does not see, is an error, as in TLC (#519).
#[test]
fn test_should_error_module_scoped_substitutions() {
    for (name, expected) in [
        (
            "module_scoped_unknown_module",
            "the module name Nope is not a module in the specification",
        ),
        (
            "module_scoped_missing_name",
            "In the configuration file, the identifier MCBallot does not appear in the specification.",
        ),
    ] {
        let path = format!("test_cases/should_error/{name}/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::PrepareError(PrepareSpecError::ConstantSubstitution(message)) => {
                assert!(message.contains(expected), "{name}.tla: {message}")
            }
            other => panic!("{name}.tla: expected the substitution error, got: {other:?}"),
        }
    }
}

/// An instance operator whose argument is not yet evaluable reads it, not a
/// binding of the same name around the call, on both engines.
#[test]
fn test_should_violate_init_instance_parameter_on_both_engines() {
    let path = "test_cases/should_violate/init_instance_parameter/init_instance_parameter.tla";
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        let result = check_loaded(Path::new(path), config);
        assert!(
            matches!(result, CheckResult::InvariantViolation(_, _)),
            "inference engine: {use_inference_engine}: the initial state x = 2, y = 2 \
             must be reached, got: {result:?}"
        );
    }
}

/// A recursion in `Init` whose conditions read a variable declared later settles once that
/// variable has a value, so the inference engine gives it one first. Both engines find TLC's
/// states.
#[test]
fn test_init_recursion_waits_for_the_variable_it_reads() {
    for use_inference_engine in [false, true] {
        let check = |name: &str| {
            let config = CheckerConfig {
                use_inference_engine,
                ..Default::default()
            };
            check_loaded(Path::new(&format!("test_cases/walker/{name}.tla")), config)
        };
        let unsettled = check("init_recursion_unsettled");
        assert!(
            matches!(unsettled, CheckResult::InvariantViolation(_, _)),
            "inference engine: {use_inference_engine}: expected the violation at y = 70, got: {unsettled:?}"
        );
        let branching = check("init_recursion_branching");
        assert!(
            matches!(&branching, CheckResult::Ok(stats) if stats.states_explored == 21),
            "inference engine: {use_inference_engine}: expected 21 states, got: {branching:?}"
        );
    }
}

/// A recursion in `Init` that reads a variable which in turn waits for the result is an error
/// on both engines, as in TLC, not a search that does not end.
#[test]
fn test_init_recursion_that_never_settles_is_an_error() {
    let expected = "undefined variable";
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        let path = Path::new("test_cases/walker/init_recursion_circular.tla");
        let result = check_loaded(path, config);
        assert!(
            matches!(&result, CheckResult::InitError(e, _) if e.to_string().contains(expected)),
            "inference engine: {use_inference_engine}: expected `{expected}`, got: {result:?}"
        );
    }
}

/// A recursive call in `Init` whose argument reads a variable without a value is an error on
/// both engines, as in TLC.
#[test]
fn test_init_growing_recursive_argument_is_an_error() {
    for use_inference_engine in [false, true] {
        let growing = check_loaded(
            Path::new("test_cases/walker/init_recursion_growing_argument.tla"),
            CheckerConfig {
                use_inference_engine,
                ..Default::default()
            },
        );
        assert!(
            matches!(&growing, CheckResult::InitError(e, _) if e.to_string().contains("undefined variable")),
            "inference engine: {use_inference_engine}: expected an undefined variable, got: {growing:?}"
        );
    }
}

/// A call that cannot be looked through until `x` has a value does not keep the inference engine
/// from taking it from `y`, declared later: both engines find the violation at `x = 2`.
#[test]
fn test_init_equality_beside_a_growing_recursion_gives_the_value() {
    let path = Path::new("test_cases/walker/init_unassigned_equality_beside_recursion.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        let result = check_loaded(path, config);
        assert!(
            matches!(result, CheckResult::InvariantViolation(_, _)),
            "inference engine: {use_inference_engine}: expected the violation at x = 2, got: {result:?}"
        );
    }
}

/// A cfg substitution of `Init` (`Init <- MCInit`) is followed by the inference
/// engine's initial-state candidates too (#239).
#[test]
fn test_should_pass_operator_substitution_on_the_inference_engine() {
    for (name, states) in [
        ("operator_substitution", 5),
        ("operator_substitution_scope", 3),
        ("operator_substitution_fairness", 4),
    ] {
        let path = format!("test_cases/should_pass/{name}/{name}.tla");
        let config = CheckerConfig {
            use_inference_engine: true,
            ..Default::default()
        };
        let result = check_loaded(Path::new(&path), config);
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == states),
            "{name}.tla: expected {states} states, got: {result:?}"
        );
    }
}

#[test]
fn test_should_error_extends_parse_error() {
    let path = Path::new("test_cases/should_error/extends_parse_error/extends_parse_error.tla");
    match check_spec_file(path) {
        CheckResult::PrepareError(PrepareSpecError::ModuleParse(message)) => {
            assert!(message.contains("module Broken"), "{message}");
            assert!(message.contains("Broken.tla:2:6"), "{message}");
        }
        other => panic!("expected PrepareSpecError::ModuleParse, got: {other:?}"),
    }
}

#[test]
fn test_should_error_definition_parse_error() {
    let path = Path::new("test_cases/should_error/definition_parse_error.tla");
    match check_spec_file(path) {
        CheckResult::PrepareError(PrepareSpecError::ConstantSubstitution(message)) => {
            assert!(
                message.contains(
                    "`Bad` is defined, but its definition did not parse: line 5, column 13: unexpected `|->`"
                ),
                "{message}"
            );
            assert!(!message.contains("did you mean"), "{message}");
        }
        other => {
            panic!("expected the substitution to report why Bad did not parse, got: {other:?}")
        }
    }
}

#[test]
fn test_should_error_instance_definition_parse_error() {
    let path = Path::new(
        "test_cases/should_error/instance_definition_parse_error/instance_definition_parse_error.tla",
    );
    let config = CheckerConfig {
        allow_deadlock: true,
        ..Default::default()
    };
    match check_loaded(path, config) {
        CheckResult::InitError(e, _) => {
            let msg = e.to_string();
            assert!(msg.contains("`Bad` is defined"), "{msg}");
            assert!(msg.contains("Helpers.tla:4:13"), "{msg}");
        }
        other => panic!("expected an Init error naming Bad, got: {other:?}"),
    }
}

#[test]
fn test_should_error_instance_definition_is_not_blamed_for_a_root_name() {
    let path =
        Path::new("test_cases/should_error/instance_definition_parse_error/instance_root_name.tla");
    let config = CheckerConfig {
        allow_deadlock: true,
        ..Default::default()
    };
    match check_loaded(path, config) {
        CheckResult::InitError(e, _) => {
            let msg = e.to_string();
            assert!(msg.contains("undefined variable 'Bad'"), "{msg}");
            assert!(!msg.contains("Helpers.tla"), "{msg}");
        }
        other => panic!("expected an undefined-variable Init error, got: {other:?}"),
    }
}

#[test]
fn test_should_error_instance_definition_used_inside_its_module() {
    let path = Path::new(
        "test_cases/should_error/instance_definition_parse_error/instance_sibling_use.tla",
    );
    let config = CheckerConfig {
        allow_deadlock: true,
        ..Default::default()
    };
    match check_loaded(path, config) {
        CheckResult::InitError(e, _) => {
            let msg = e.to_string();
            assert!(msg.contains("`Bad` is defined"), "{msg}");
            assert!(msg.contains("Helpers.tla:4:13"), "{msg}");
        }
        other => panic!("expected an Init error naming Bad, got: {other:?}"),
    }
}

#[test]
fn test_should_error_infix_operator_that_did_not_parse() {
    let spec = parse(
        "VARIABLE x\na \\prec b == a < ]\nInit == x = 0\nNext == x' = IF 1 \\prec 2 THEN 1 ELSE 0",
    )
    .expect("spec parses");
    match check(&spec, &Env::new(), &CheckerConfig::default()) {
        CheckResult::NextError(e, ..) => {
            let msg = e.to_string();
            assert!(
                msg.contains("`\\prec` is defined, but its definition did not parse: line 2"),
                "{msg}"
            );
        }
        other => panic!("expected a Next error naming \\prec, got: {other:?}"),
    }
}

#[test]
fn test_should_error_symmetry_that_did_not_parse() {
    let mut spec = parse(
        "EXTENDS TLC\nCONSTANT P\nVARIABLE x\nPerms == Permutations(P) \\cup [a |-> ]\nInit == x \\in P\nNext == x' \\in P",
    )
    .expect("spec parses");
    let cfg = parse_cfg("CONSTANT P = {p1, p2}\nINIT Init\nNEXT Next\nSYMMETRY Perms\n")
        .expect("cfg parses");
    let Err(message) = apply_config(
        &cfg,
        &mut spec,
        &mut Env::new(),
        &mut CheckerConfig::default(),
        &[],
        &[],
        false,
    ) else {
        panic!("SYMMETRY Perms must report why Perms did not parse");
    };
    assert!(
        message.contains("SYMMETRY `Perms` is defined, but its definition did not parse: line 4"),
        "{message}"
    );
}

#[test]
fn test_should_pass_definition_followed_by_a_stray_separator() {
    let spec = parse("VARIABLE x\nInit == x = 0\nNext == x' = 1 - x ;\nInvRange == x \\in {0, 1}")
        .expect("spec parses");
    match check(&spec, &Env::new(), &CheckerConfig::default()) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        other => panic!("a separator after Next must not fail it, got: {other:?}"),
    }
}

#[test]
fn test_should_pass_proofs_with_assume_prove() {
    let spec = parse(
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nTHEOREM Lem == ASSUME NEW S, NEW y \\in S PROVE y \\in S\n  <1>1. ASSUME NEW z PROVE z = z\n    OBVIOUS\n  <1>2. QED BY <1>1\nInvRange == x \\in {0, 1}",
    )
    .expect("spec parses");
    match check(&spec, &Env::new(), &CheckerConfig::default()) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        other => panic!("proofs must not stop the check, got: {other:?}"),
    }
}

#[test]
fn test_should_error_invariant_that_did_not_parse() {
    let spec =
        parse("VARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInvBounded == x < 3 /\\ (x -+-> x)")
            .expect("spec parses");
    match check(&spec, &Env::new(), &CheckerConfig::default()) {
        CheckResult::InvariantError(e, ..) => {
            let msg = e.to_string();
            assert!(
                msg.contains("`InvBounded` is defined, but its definition did not parse: line 4"),
                "{msg}"
            );
        }
        other => panic!("expected InvBounded to fail with its parse error, got: {other:?}"),
    }
}

#[test]
fn test_should_error_assume_before_a_proof_is_checked() {
    let spec = parse(
        "EXTENDS Naturals\nCONSTANT N\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % N\nASSUME N \\in Nat \\ {0, 1, 2, 3}\nUSE DEF Init",
    )
    .expect("spec parses");
    let mut domains = Env::new();
    domains.insert("N".into(), Value::Int(2));
    match check(&spec, &domains, &CheckerConfig::default()) {
        CheckResult::PrepareError(PrepareSpecError::AssumeViolation(_)) => {}
        other => panic!("the ASSUME must be checked and fail for N = 2, got: {other:?}"),
    }
}

#[test]
fn test_should_error_instance_that_did_not_parse() {
    let spec =
        parse("VARIABLE x\nM == INSTANCE Foo WITH p <- [a |-> ]\nInit == x = M!Op\nNext == x' = x")
            .expect("spec parses");
    match check(&spec, &Env::new(), &CheckerConfig::default()) {
        CheckResult::InitError(e, _) => {
            let msg = e.to_string();
            assert!(
                msg.contains("`M` is defined, but its definition did not parse: line 2"),
                "{msg}"
            );
        }
        other => panic!("expected M!Op to fail with M's parse error, got: {other:?}"),
    }
}

#[test]
fn test_should_error_prefixed_init_that_did_not_parse() {
    let spec = parse("VARIABLE x\nTPInit == x = ]\nTPNext == x' = x").expect("spec parses");
    match check(&spec, &Env::new(), &CheckerConfig::default()) {
        CheckResult::InitError(e, _) => {
            let msg = e.to_string();
            assert!(
                msg.contains("`TPInit` is defined, but its definition did not parse: line 2"),
                "{msg}"
            );
        }
        other => panic!("expected an Init error naming TPInit, got: {other:?}"),
    }
}

#[test]
fn test_should_error_extends_definition_parse_error_named_by_cfg() {
    let path = Path::new(
        "test_cases/should_error/extends_definition_parse_error/extends_definition_parse_error.tla",
    );
    let input = fs::read_to_string(path).expect("read spec");
    let mut spec = parse(&input).expect("spec parses");
    tla_checker::modules::merge_extended_declarations(&mut spec, path).expect("Base parses");
    let cfg = parse_cfg(&fs::read_to_string(path.with_extension("cfg")).expect("read cfg"))
        .expect("cfg parses");
    let mut config = CheckerConfig::default();
    let Err(message) = apply_config(
        &cfg,
        &mut spec,
        &mut Env::new(),
        &mut config,
        &[],
        &[],
        false,
    ) else {
        panic!("INVARIANT InvBase must report why InvBase did not parse");
    };
    assert!(
        message.contains("INVARIANT `InvBase` is defined, but its definition did not parse"),
        "{message}"
    );
    assert!(message.contains("Base.tla:3:23"), "{message}");
}

#[test]
fn test_should_pass_unused_unsupported_definitions() {
    let path = Path::new("test_cases/should_pass/unused_unsupported_definitions.tla");
    let spec = parse(&fs::read_to_string(path).expect("fixture exists")).expect("spec parses");
    assert!(
        spec.unparsed_definition("Hidden").is_some(),
        "Hidden must not parse"
    );
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        other => {
            panic!("unused definitions that do not parse must not stop the check, got: {other:?}")
        }
    }
}

fn module_cycle_error(path: &str) -> String {
    match check_spec_file_allow_deadlock(Path::new(path)) {
        CheckResult::PrepareError(PrepareSpecError::ModuleParse(message)) => message,
        other => panic!("{path} should report a module cycle, got: {other:?}"),
    }
}

#[test]
fn test_should_error_extends_cycle() {
    assert_eq!(
        module_cycle_error("test_cases/should_error/extends_cycle/extends_cycle.tla"),
        "cyclic module dependency: CycleA -> CycleB -> CycleA"
    );
}

#[test]
fn test_should_error_instance_cycle() {
    assert_eq!(
        module_cycle_error("test_cases/should_error/instance_cycle/instance_cycle.tla"),
        "cyclic module dependency: InstA -> InstB -> InstA"
    );
}

#[test]
fn test_should_error_unnamed_instance_cycle() {
    assert_eq!(
        module_cycle_error(
            "test_cases/should_error/unnamed_instance_cycle/unnamed_instance_cycle.tla"
        ),
        "cyclic module dependency: InstA -> InstB -> InstA"
    );
}

#[test]
fn test_should_error_extends_instance_cycle() {
    assert_eq!(
        module_cycle_error(
            "test_cases/should_error/extends_instance_cycle/extends_instance_cycle.tla"
        ),
        "cyclic module dependency: ExtA -> ExtB -> ExtA"
    );
}

#[test]
fn test_constant_override_user_wins() {
    let path = Path::new("test_cases/should_pass/constant_override.tla");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let spec = parse(&input).expect("failed to parse spec");

    let mut custom_set = BTreeSet::new();
    custom_set.insert(Value::Str("a".into()));
    custom_set.insert(Value::Str("b".into()));
    custom_set.insert(Value::Str("c".into()));

    let mut domains = Env::new();
    domains.insert(Arc::from("BOOLEAN"), Value::set(custom_set));

    let config = CheckerConfig {
        allow_deadlock: true,
        ..Default::default()
    };
    let result = check(&spec, &domains, &config);

    match result {
        CheckResult::Ok(stats) => {
            assert_eq!(
                stats.states_explored, 3,
                "BOOLEAN overridden to {{a,b,c}} should produce 3 states, got {}",
                stats.states_explored
            );
        }
        other => panic!(
            "constant_override.tla with BOOLEAN={{a,b,c}} should pass, got: {:?}",
            other
        ),
    }
}

#[test]
fn test_parameterized_instance_in_init() {
    let path = Path::new("test_cases/should_pass/param_instance_init.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "param_instance_init.tla should pass, got: {:?}",
        result
    );
}

/// A parameterized-instance action in the next-state relation
/// (`Channel(id)!Send(msg)` under `\E id \in Ids`). The `WITH buffer <-
/// channels[id]` substitution places `id` under a prime, so resolving the
/// instance with `id` as a symbolic variable rather than its bound value makes
/// `prime_expr` produce an undefined `id'`. Both engines must reach the same 9
/// reachable states.
#[test]
fn test_parameterized_instance_in_next() {
    let path = Path::new("test_cases/should_pass/parameterized_instance.tla");
    match check_spec_file_allow_deadlock(path) {
        CheckResult::Ok(stats) => assert_eq!(
            stats.states_explored, 9,
            "parameterized_instance.tla should reach 9 states"
        ),
        other => panic!("parameterized_instance.tla should pass, got: {other:?}"),
    }
}

#[test]
fn test_parameterized_instance_init_unbound_var() {
    let path = Path::new("test_cases/should_pass/param_instance_init_unbound.tla");
    let result = check_spec_file_allow_deadlock(path);
    match result {
        CheckResult::Ok(stats) => {
            assert_eq!(
                stats.states_explored, 1,
                "should find exactly 1 initial state"
            );
        }
        other => panic!("param_instance_init_unbound.tla should pass, got: {other:?}"),
    }
}

#[test]
fn test_parameterized_inv_prefix_not_misclassified() {
    let path = Path::new("test_cases/should_pass/parameterized_inv_prefix.tla");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let spec = parse(&input).expect("parse should succeed");
    assert_eq!(
        spec.invariants.len(),
        1,
        "only zero-arg InvCounter should be auto-detected, not InvokeAction/InitNode/NextStep"
    );
    assert_eq!(spec.invariant_names[0].as_deref(), Some("InvCounter"));
}

fn run_with_large_stack<F: FnOnce() + Send + 'static>(f: F) {
    std::thread::Builder::new()
        .stack_size(16 * 1024 * 1024)
        .spawn(f)
        .expect("failed to spawn thread")
        .join()
        .expect("thread panicked");
}

#[test]
fn test_should_pass_fr_list() {
    run_with_large_stack(|| {
        let path = Path::new("test_cases/should_pass/FRList.tla");
        let result = check_spec_file_allow_deadlock(path);
        assert!(
            matches!(result, CheckResult::Ok(_)),
            "FRList.tla should pass all structural invariants, got: {result:?}"
        );
    });
}

#[test]
fn test_should_pass_fr_list_lin() {
    run_with_large_stack(|| {
        let path = Path::new("test_cases/should_pass/FRListLin.tla");
        let result = check_spec_file_allow_deadlock(path);
        assert!(
            matches!(result, CheckResult::Ok(_)),
            "FRListLin.tla should pass linearizability + structural invariants, got: {result:?}"
        );
    });
}

#[test]
fn test_official_voting_bounded() {
    let path = Path::new("test_cases/official/Voting.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "Voting.tla (bounded Ballot) should pass, got: {:?}",
        result
    );
}

#[test]
fn test_official_paxos_bounded() {
    let path = Path::new("test_cases/official/Paxos.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "Paxos.tla (bounded Ballot) should pass, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_symbolic_nat() {
    let path = Path::new("test_cases/should_pass/symbolic_nat.tla");
    let config = CheckerConfig {
        allow_deadlock: true,
        symbolic_integers: true,
        ..Default::default()
    };
    let result = check_spec_file_with_config(path, config);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "symbolic_nat.tla should pass under --symbolic-integers, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_symbolic_nat_via_cfg_directive() {
    // No manual config: the adjacent .cfg's `SYMBOLIC_INTEGERS TRUE` alone must
    // enable symbolic Nat/Int.
    let path = Path::new("test_cases/should_pass/symbolic_nat.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "symbolic_nat.tla should pass via the SYMBOLIC_INTEGERS cfg directive, got: {:?}",
        result
    );
}

fn bounded_integer_warnings_after(
    path: &str,
    symbolic_integers: bool,
) -> (CheckResult, Vec<String>) {
    let config = CheckerConfig {
        allow_deadlock: true,
        symbolic_integers,
        ..Default::default()
    };
    let result = check_spec_file_with_config(Path::new(path), config);
    (result, tla_checker::eval::bounded_integer_warnings())
}

fn assert_one_bounded_integer_warning(warnings: &[String], expected: &str) {
    assert_eq!(warnings.len(), 1, "expected one warning, got: {warnings:?}");
    assert!(
        warnings[0].contains(expected) && warnings[0].contains("--symbolic-integers"),
        "expected a warning about {expected}, got: {warnings:?}"
    );
}

/// `1000 \in Nat` is TRUE although the run bounds `Nat` to `0..100`: membership
/// is decided exactly, as in TLC (1 distinct state, no error), without a warning
/// (#600).
#[test]
fn test_bounded_nat_membership_is_exact() {
    let (result, warnings) = bounded_integer_warnings_after(
        "test_cases/bounded_integers/bounded_nat_membership.tla",
        false,
    );
    assert!(
        matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 1),
        "TLC finds 1 distinct state, got: {result:?}"
    );
    assert!(warnings.is_empty(), "got: {warnings:?}");
}

#[test]
fn test_bounded_nat_membership_does_not_warn_with_symbolic_integers() {
    let (result, warnings) = bounded_integer_warnings_after(
        "test_cases/bounded_integers/bounded_nat_membership.tla",
        true,
    );
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
    assert!(warnings.is_empty(), "got: {warnings:?}");
}

/// Membership in a `UNION`, in a filter over a function set or `SUBSET`, or in
/// an operator call or `LET` that builds a `UNION` is tested without building
/// the set, as TLC does, so `Nat` in them is never enumerated (#233).
#[test]
fn test_lazy_set_membership_does_not_build_the_set() {
    let (result, warnings) = bounded_integer_warnings_after(
        "test_cases/should_pass/lazy_set_membership/lazy_set_membership.tla",
        false,
    );
    match result {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("lazy_set_membership.tla should pass, got: {other:?}"),
    }
    assert!(warnings.is_empty(), "got: {warnings:?}");
    let (result, warnings) = bounded_integer_warnings_after(
        "test_cases/should_violate/lazy_set_membership/lazy_set_membership_violated.tla",
        false,
    );
    match result {
        CheckResult::InvariantViolation(cex, _) => {
            let x = cex.trace.last().and_then(|s| s.values.first());
            assert_eq!(x, Some(&Value::Int(3)));
        }
        other => panic!("lazy_set_membership_violated.tla should violate at x = 3, got: {other:?}"),
    }
    assert!(warnings.is_empty(), "got: {warnings:?}");
}

/// A `UNION` of two or more sets is built, as TLC builds every member when it
/// sorts them, and a filter over a set TLC enumerates evaluates its predicate on
/// every element, so their errors are reported as in TLC (#233), also over
/// `A \cap STRING`, which TLC reduces to the elements of `A` in `STRING`.
#[test]
fn test_lazy_set_membership_reports_errors_tlc_reports() {
    for (name, expected) in [
        ("union_member_error", "sequence index 5 out of bounds"),
        ("filter_predicate_error", "division by zero"),
        ("union_incomparable_member", "string \"a\" with non-string"),
        ("union_member_filter_error", "division by zero"),
        ("filter_reduced_domain_error", "division by zero"),
    ] {
        let path = format!("test_cases/should_error/lazy_set_membership/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::InvariantError(e, ..) => {
                assert!(e.to_string().contains(expected), "{name}: got: {e}")
            }
            other => panic!("{name} should fail with {expected}, got: {other:?}"),
        }
    }
}

/// `x \in Counter` with `Counter == Nat` holds at `x = 150`, as in TLC (4
/// distinct states, no error) (#600).
#[test]
fn test_bounded_nat_reached_through_a_definition_is_exact() {
    let (result, warnings) = bounded_integer_warnings_after(
        "test_cases/bounded_integers/bounded_nat_through_definition.tla",
        false,
    );
    assert!(
        matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 4),
        "TLC finds 4 distinct states, got: {result:?}"
    );
    assert!(warnings.is_empty(), "got: {warnings:?}");
}

/// The last state of a violation of `bounded_int_notin.tla` or
/// `bounded_nat_subseteq.tla`.
fn violating_x(result: &CheckResult) -> Option<&Value> {
    match result {
        CheckResult::InvariantViolation(cex, _) => {
            cex.trace.last().and_then(|state| state.values.first())
        }
        _ => None,
    }
}

/// `-120 \notin Int` is FALSE, so `InvOutside` is violated at `x = -120`, as in
/// TLC (3 distinct states) (#600).
#[test]
fn test_bounded_int_notin_is_exact() {
    let (result, warnings) =
        bounded_integer_warnings_after("test_cases/bounded_integers/bounded_int_notin.tla", false);
    assert_eq!(
        violating_x(&result),
        Some(&Value::Int(-120)),
        "got: {result:?}"
    );
    assert!(warnings.is_empty(), "got: {warnings:?}");
}

/// `{200, 1} \subseteq Nat` is TRUE, so `InvLarge` is violated at `x = 200`, as
/// in TLC (3 distinct states) (#600).
#[test]
fn test_bounded_nat_subseteq_is_exact() {
    let (result, warnings) = bounded_integer_warnings_after(
        "test_cases/bounded_integers/bounded_nat_subseteq.tla",
        false,
    );
    assert_eq!(
        violating_x(&result),
        Some(&Value::Int(200)),
        "got: {result:?}"
    );
    assert!(warnings.is_empty(), "got: {warnings:?}");
}

/// Membership of integers outside `0..100` in `Nat` and `Int` is exact in `Init`,
/// `Next`, invariants and properties: `\in`, `\notin`, through a definition,
/// `\subseteq`, `SUBSET Nat`, `[a : Nat]`, `[{1} -> Nat]`, `Seq(Nat)`,
/// `Nat \X Nat`, `Nat \ {0}`, `Nat \cup {-1}`, `{n \in Nat : n > 5}` and
/// `Int \ Nat`. TLC: 3 distinct states, no error (#600).
#[test]
fn test_should_pass_exact_integer_membership() {
    for (inference, result) in
        check_on_both_engines("test_cases/should_pass/exact_integer_membership.tla")
    {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 3),
            "inference engine: {inference}: TLC finds 3 distinct states, got: {result:?}"
        );
    }
}

/// Sets built from `Nat`, `Int`, `STRING`, `SUBSET Nat` or `Seq(S)` are decided
/// without the bound (#654, #655): an intersection or difference from its finite
/// side, membership through a filter, `LET`, `IF`, `CASE`, definition or `DOMAIN`.
/// TLC: 2 distinct states, no error.
#[test]
fn test_should_pass_infinite_set_operators() {
    let path = "test_cases/should_pass/infinite_integer_sets/InfiniteSetOperators.tla";
    for (inference, result) in check_on_both_engines(path) {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 2),
            "inference engine: {inference}: TLC finds 2 distinct states, got: {result:?}"
        );
    }
    let (_, warnings) = bounded_integer_warnings_after(path, false);
    assert!(warnings.is_empty(), "got: {warnings:?}");
}

/// A variable cannot hold `{n \in Nat : P}`, whose elements beyond the bound would
/// be lost: `1000 \in s` was FALSE (#654). TLC fails to enumerate it too.
#[test]
fn test_should_error_truncated_set_in_variable() {
    for name in ["TruncatedInInit", "TruncatedInNext"] {
        let path = format!("test_cases/should_error/truncated_set_in_variable/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            let error = match &result {
                CheckResult::InitError(error, _) | CheckResult::NextError(error, ..) => {
                    error.to_string()
                }
                other => panic!("{name} inference={inference}: expected an error, got: {other:?}"),
            };
            assert!(
                error.contains("built from the infinite set Nat"),
                "{name} inference={inference}: {error}"
            );
        }
    }
}

/// `\subset`, `\supset` and `\supseteq` have no meaning of their own in TLA+: a
/// module defines them (#657), and a use of one it does not define fails.
#[test]
fn test_subset_symbols_are_user_defined() {
    let defined = Path::new("test_cases/should_pass/infinite_integer_sets/UserSubset.tla");
    let result = check_spec_file(defined);
    assert!(
        matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 1),
        "TLC finds 1 distinct state, got: {result:?}"
    );
    let undefined = Path::new("test_cases/should_error/undefined_subset/UndefinedSubset.tla");
    match check_spec_file(undefined) {
        CheckResult::InvariantError(error, ..) => assert!(
            error.to_string().contains(r"\subset"),
            "the error names the operator, got: {error}"
        ),
        other => panic!("an undefined operator is an error, got: {other:?}"),
    }
}

#[test]
fn test_bounded_nat_quantifier_warns_once() {
    let (result, warnings) = bounded_integer_warnings_after(
        "test_cases/bounded_integers/bounded_nat_quantifier.tla",
        false,
    );
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
    assert_one_bounded_integer_warning(&warnings, "Nat was enumerated as 0..100");
}

#[test]
fn test_in_bound_and_non_integer_membership_does_not_warn() {
    let (result, warnings) = bounded_integer_warnings_after(
        "test_cases/should_pass/bounded_integers_in_bound.tla",
        false,
    );
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
    assert!(warnings.is_empty(), "got: {warnings:?}");
}

#[test]
fn test_bounded_integer_warning_does_not_carry_into_the_next_run() {
    let (_, first) = bounded_integer_warnings_after(
        "test_cases/bounded_integers/bounded_nat_quantifier.tla",
        false,
    );
    assert_eq!(first.len(), 1, "got: {first:?}");
    let (result, second) = bounded_integer_warnings_after(
        "test_cases/should_pass/bounded_integers_in_bound.tla",
        false,
    );
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
    assert!(second.is_empty(), "got: {second:?}");
}

#[test]
fn test_should_pass_prime_defined_op() {
    // `NonNegative'` must distribute the prime to `x' >= 0`; a regression that
    // dropped the prime would let x = -5 become reachable and violate Inv.
    let path = Path::new("test_cases/should_pass/prime_defined_op.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "priming a defined operator should distribute over its body, got: {:?}",
        result
    );
}

#[test]
fn test_should_pass_action_constraint() {
    for (name, states) in [("action_constraint", 7), ("action_constraint_deadlock", 4)] {
        let path = format!("test_cases/should_pass/{name}/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, states, "{name}"),
            other => panic!("{name}.tla should pass, got: {other:?}"),
        }
    }
}

/// `--check-refinement` checks every generated transition, as TLC checks the
/// refinement's `[][Next]_v` as an implied action: the `x' = x + 3` step leaves
/// the model through an `ACTION_CONSTRAINT` or a `CONSTRAINT`, and is still no
/// abstract step.
#[test]
fn test_refinement_checks_transitions_outside_constraints() {
    for name in ["refinement_outside_action", "refinement_outside_constraint"] {
        let path = format!("test_cases/should_violate/{name}/{name}.tla");
        let config = CheckerConfig {
            allow_deadlock: true,
            check_refinement: Some("A".into()),
            ..Default::default()
        };
        assert!(
            matches!(
                check_spec_file_with_config(Path::new(&path), config),
                CheckResult::RefinementViolation(..)
            ),
            "{name} must be caught as a refinement violation"
        );
    }
}

#[test]
fn test_should_pass_instance_infix_names_and_variable_arguments() {
    for (name, states) in [
        ("instance_infix_names", 3),
        ("parameterized_instance_unchanged", 3),
    ] {
        let path = format!("test_cases/should_pass/{name}/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, states, "{name}"),
            other => panic!("{name}.tla should pass, got: {other:?}"),
        }
    }
}

#[test]
fn test_should_violate_parameterized_instance_variable() {
    let path = Path::new(
        "test_cases/should_violate/parameterized_instance_variable/parameterized_instance_variable.tla",
    );
    assert!(
        matches!(check_spec_file(path), CheckResult::InvariantViolation(..)),
        "P(a)!Step must step the variable a"
    );
}

/// As in TLC, a successor's `CONSTRAINT` is evaluated before the
/// `ACTION_CONSTRAINT`, and the action constraint only when the state
/// constraint holds: `f[x']` is never applied outside `f`'s domain here, while
/// `g[x]` is, and its error is reported.
#[test]
fn test_constraint_before_action_constraint() {
    let path = Path::new("test_cases/should_pass/constraint_order/constraint_order.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4),
        other => panic!("constraint_order.tla should pass, got: {other:?}"),
    }
    let path =
        Path::new("test_cases/should_error/constraint_order_error/constraint_order_error.tla");
    assert!(
        matches!(
            check_spec_file(path),
            CheckResult::SuccessorError(tla_checker::checker::SuccessorCheck::Constraint, ..)
        ),
        "g[4] in the CONSTRAINT must be reported"
    );
}

/// A successor outside the `CONSTRAINT` that breaks both an invariant and the
/// refinement is reported for the invariant, as TLC checks invariants before
/// implied actions.
#[test]
fn test_refinement_after_invariant_on_excluded_successor() {
    let path = Path::new(
        "test_cases/should_violate/refinement_after_invariant/refinement_after_invariant.tla",
    );
    let config = CheckerConfig {
        allow_deadlock: true,
        check_refinement: Some("A".into()),
        ..Default::default()
    };
    assert!(
        matches!(
            check_spec_file_with_config(path, config),
            CheckResult::InvariantViolation(..)
        ),
        "the invariant must be reported before the refinement"
    );
}

/// On a transition outside the constraints, the constraints and the successor's
/// invariants are evaluated before the `PROPERTY` action parts, as in TLC: the
/// invariant is reported, and an `ACTION_CONSTRAINT` that cannot be evaluated is
/// reported as such.
#[test]
fn test_constraints_and_invariants_before_action_properties() {
    let path = Path::new(
        "test_cases/should_violate/invariant_before_action_property/invariant_before_action_property.tla",
    );
    assert!(
        matches!(check_spec_file(path), CheckResult::InvariantViolation(..)),
        "the invariant must be reported before the action property"
    );
    let path =
        Path::new("test_cases/should_error/action_constraint_error/action_constraint_error.tla");
    assert!(
        matches!(
            check_spec_file(path),
            CheckResult::SuccessorError(tla_checker::checker::SuccessorCheck::ActionConstraint, ..)
        ),
        "f[2] in the ACTION_CONSTRAINT must be reported"
    );
}

/// A successor's `CONSTRAINT` and, when it is outside the constraints, its
/// invariants are evaluated at the successor's level, as in TLC:
/// `TLCGet("level")` is one more than that of the state it comes from.
#[test]
fn test_successor_level_in_constraints_and_excluded_invariants() {
    let path = Path::new("test_cases/should_pass/constraint_level/constraint_level.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        other => panic!("constraint_level.tla should pass, got: {other:?}"),
    }
    let path = Path::new(
        "test_cases/should_violate/excluded_successor_level/excluded_successor_level.tla",
    );
    assert!(
        matches!(check_spec_file(path), CheckResult::InvariantViolation(..)),
        "TLCGet(\"level\") <= 3 must fail at the excluded successor of level 4"
    );
    let path = Path::new(
        "test_cases/should_violate/excluded_successor_every_level/excluded_successor_every_level.tla",
    );
    assert!(
        matches!(check_spec_file(path), CheckResult::InvariantViolation(..)),
        "x = 99 reached again at level 3 must be checked again"
    );
}

#[test]
fn test_should_error_action_constraint_definition_did_not_parse() {
    let mut spec = parse(
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 0 /\\ x' = x + 1\nAC == x' \\in {1, 2, }",
    )
    .expect("spec parses");
    let cfg = parse_cfg("INIT Init\nNEXT Next\nACTION_CONSTRAINT AC\n").expect("cfg parses");
    let Err(message) = apply_config(
        &cfg,
        &mut spec,
        &mut Env::new(),
        &mut CheckerConfig::default(),
        &[],
        &[],
        false,
    ) else {
        panic!("ACTION_CONSTRAINT AC must report why AC did not parse");
    };
    assert!(
        message.contains("ACTION_CONSTRAINT `AC` is defined, but its definition did not parse"),
        "{message}"
    );
}

/// `(ENABLED A)'` is `ENABLED A` evaluated in the next state, as in TLC, not
/// `ENABLED` of `A` with its variables primed (#249).
#[test]
fn test_should_pass_primed_enabled() {
    for (name, states) in [
        ("primed_enabled_E1", 2),
        ("primed_enabled_E2", 1),
        ("primed_enabled_E3", 2),
        ("primed_enabled_E4", 4),
        ("primed_enabled_E5", 2),
        ("primed_enabled_Plet", 2),
        ("primed_enabled_Plet2", 2),
        ("primed_enabled_Psublet", 2),
    ] {
        let path = format!("test_cases/should_pass/primed_enabled/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, states, "{name}"),
            other => panic!("{name}.tla should pass, got: {other:?}"),
        }
    }
}

#[test]
fn test_should_pass_symmetry_definitions() {
    for (name, states) in [
        ("symmetry_defined_set", 1),
        ("symmetry_union", 2),
        ("symmetry_mixed_members", 2),
        ("symmetry_overlapping", 2),
        ("symmetry_large_union", 2),
    ] {
        let path = format!("test_cases/should_pass/{name}/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, states, "{name}"),
            other => panic!("{name}.tla should pass, got: {other:?}"),
        }
    }
}

/// Symmetric sets given more than once, or overlapping, are one set: a constant
/// naming the set the cfg `SYMMETRY` already permutes (as MCP's `symmetry` input
/// adds one), or `--symmetry S --symmetry T` with `S` and `T` sharing an element,
/// keeps the symmetry group small enough to check liveness on its expansion. A
/// recursive definition (`Sym == Permutations({a, b}) \cup Sym`, where TLC
/// overflows its stack) is followed once: it holds the 2 permutations of
/// `{a, b}`, no more than the 2 arguments of its union, so it is not applied, as
/// TLC applies none then: 2 states.
#[test]
fn test_symmetry_sets_given_twice_or_overlapping() {
    for (name, constants, max_states) in [
        ("symmetry_constant_and_definition", vec!["S"], 20),
        ("symmetry_overlapping_constants", vec!["S", "T"], 1_000_000),
    ] {
        let path = format!("test_cases/should_pass/{name}/{name}.tla");
        let config = CheckerConfig {
            symmetric_constants: constants.into_iter().map(Into::into).collect(),
            max_states: Some(max_states),
            ..Default::default()
        };
        assert!(
            matches!(
                check_spec_file_with_config(Path::new(&path), config),
                CheckResult::Ok(_)
            ),
            "{name} must pass"
        );
    }
    let path = Path::new("test_cases/should_pass/symmetry_recursive/symmetry_recursive.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        other => panic!("symmetry_recursive.tla should pass, got: {other:?}"),
    }
}

/// Liveness under a `SYMMETRY` whose sets hold elements no state uses is checked
/// on the expanded graph: permuting those elements renames no state, so they do
/// not count toward the size of the group, which would otherwise make liveness
/// fall back to the representatives and report a cycle that is no behavior.
#[test]
fn test_liveness_symmetry_with_unused_elements() {
    let path =
        Path::new("test_cases/should_pass/symmetry_unused_elements/symmetry_unused_elements.tla");
    assert!(
        matches!(check_spec_file(path), CheckResult::Ok(_)),
        "Prop holds under SF for every element of S"
    );
}

/// Liveness under `SYMMETRY` keeps a symmetric set whole once any element of it
/// is held: the states that rename the held element to one no representative
/// holds (`x = b` when every representative has `x = a`) are behaviors too, and
/// they violate these properties, as TLC without `SYMMETRY` reports.
#[test]
fn test_liveness_symmetry_keeps_held_sets_whole() {
    for name in ["symmetry_held_element", "symmetry_chosen_element"] {
        let path = format!("test_cases/should_violate/{name}/{name}.tla");
        assert!(
            matches!(
                check_spec_file(Path::new(&path)),
                CheckResult::LivenessViolation(..)
            ),
            "{name} must be a liveness violation"
        );
    }
}

/// As in TLC, `%` needs a positive divisor (#189) and `TLCGet` of an index
/// `TLCSet` never set is an error (#193), where tla-rs used to give a value.
#[test]
fn test_should_error_evaluations_tlc_rejects() {
    for (name, message) in [
        (
            "mod_nonpositive_divisor",
            "second argument of % should be a positive number",
        ),
        ("tlcget_unset_index", "no value was set at index 42"),
    ] {
        let path = format!("test_cases/should_error/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::InvariantError(error, ..) => {
                let text = format!("{error:?}");
                assert!(text.contains(message), "{name}: {text}");
            }
            other => panic!("{name}.tla must fail evaluating its invariant, got: {other:?}"),
        }
    }
}

/// Each check starts with no `TLCSet` values: one set by an earlier check, as in
/// the runs of a `--sweep` or the calls of an MCP server, is not read by a later
/// one, which TLC would report as unset.
#[test]
fn test_tlcset_values_do_not_outlive_a_check() {
    assert!(matches!(
        check_spec_file(Path::new("test_cases/should_pass/tlcset_index.tla")),
        CheckResult::Ok(_)
    ));
    assert!(
        matches!(
            check_spec_file(Path::new("test_cases/should_error/tlcget_unset_index.tla")),
            CheckResult::InvariantError(..)
        ),
        "index 42, set by the previous check, must be unset again"
    );
}

/// A non-boolean invariant reports the value it gave (#195), not `Bool`.
#[test]
fn test_should_error_invariant_not_boolean() {
    let path = Path::new("test_cases/should_error/invariant_not_boolean.tla");
    match check_spec_file(path) {
        CheckResult::InvariantError(tla_checker::eval::EvalError::TypeMismatch { got, .. }, ..) => {
            assert_eq!(got, Value::Int(7));
        }
        other => panic!("InvOk == 7 must be a type mismatch, got: {other:?}"),
    }
}

/// A non-boolean `ASSUME` reports the value it gave, as an invariant does (#195).
#[test]
fn test_should_error_assume_not_boolean() {
    let path = Path::new("test_cases/should_error/assume_not_boolean.tla");
    match check_spec_file(path) {
        CheckResult::PrepareError(PrepareSpecError::AssumeError(
            _,
            tla_checker::eval::EvalError::TypeMismatch { got, .. },
        )) => assert_eq!(got, Value::Int(3)),
        other => panic!("ASSUME 3 must be a type mismatch, got: {other:?}"),
    }
}

/// A LET inside an item of a junction list in an IF branch ends at the next
/// bullet (#206), as in TLC: 3 states, where the LET used to take the next
/// item into its body.
#[test]
fn test_should_pass_let_in_branch_junction() {
    let path = Path::new("test_cases/should_pass/let_in_branch_junction.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("let_in_branch_junction.tla should pass, got: {other:?}"),
    }
}

/// An operator argument or a `LET` definition that fails to evaluate is an error
/// only where it is used (#296), as in TLC: 4 states with no error, where
/// `7 \div 0` used to stop the check.
#[test]
fn test_should_pass_lazy_unused_argument() {
    let path = Path::new("test_cases/should_pass/lazy_unused_argument.tla");
    match check_spec_file_allow_deadlock(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4),
        other => panic!("lazy_unused_argument.tla should pass, got: {other:?}"),
    }
}

/// Deferred arguments that build on each other through recursion or `LET` are
/// checked without walking every earlier deferred argument again (#296): a chain
/// 1000 levels deep, and 40 levels that each use the previous one twice, pass as
/// in TLC (1 state, no error), where that walk overflowed the stack and took time
/// exponential in the levels.
#[test]
fn test_should_pass_lazy_deferred_chain_and_shared() {
    for name in ["lazy_deferred_chain", "lazy_deferred_shared"] {
        let check = std::thread::spawn(move || {
            let path = format!("test_cases/should_pass/{name}.tla");
            matches!(
                check_spec_file(Path::new(&path)),
                CheckResult::Ok(stats) if stats.states_explored == 1
            )
        });
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(60);
        while !check.is_finished() && std::time::Instant::now() < deadline {
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
        assert!(check.is_finished(), "{name}: still running after 60s");
        assert!(matches!(check.join(), Ok(true)), "{name}");
    }
}

/// A failing argument is closed over the caller's bindings before it takes the
/// parameter's place (#296): the `z` of `1 \div z` is the caller's `\A z`, not
/// the parameter of the callee's `G(z)`, so the division by zero is reported, as
/// in TLC.
#[test]
fn test_should_error_lazy_argument_not_captured() {
    let path = Path::new("test_cases/should_error/lazy_argument_not_captured.tla");
    match check_spec_file(path) {
        CheckResult::InvariantError(e, ..) => {
            assert!(e.to_string().contains("division by zero"), "got: {e}")
        }
        other => panic!("1 \\div 0 reaches the body, got: {other:?}"),
    }
}

/// The arguments that evaluate are evaluated once when another one fails (#296):
/// the `TLCSet` runs once, as in TLC.
#[test]
fn test_should_pass_lazy_argument_side_effect() {
    let path = Path::new("test_cases/should_pass/lazy_argument_side_effect.tla");
    assert!(
        matches!(check_spec_file_allow_deadlock(path), CheckResult::Ok(_)),
        "TLCSet must run once"
    );
}

/// An instance call's unused failing argument is not an error either (#296).
#[test]
fn test_should_pass_lazy_instance_argument() {
    let path =
        Path::new("test_cases/should_pass/lazy_instance_argument/lazy_instance_argument.tla");
    assert!(
        matches!(check_spec_file_allow_deadlock(path), CheckResult::Ok(_)),
        "I!Second does not use its first argument"
    );
}

/// A deferred argument keeps a primed state variable a name (#296): `6 \div x'`
/// is evaluated in the next state, where `x' = 0`, as in TLC, not with the
/// current `x = 1`.
#[test]
fn test_should_error_lazy_primed_argument() {
    let path = Path::new("test_cases/should_error/lazy_primed_argument.tla");
    match check_spec_file_allow_deadlock(path) {
        CheckResult::NextError(e, ..) => {
            assert!(e.to_string().contains("division by zero"), "got: {e}")
        }
        other => panic!("6 \\div x' is 6 \\div 0, got: {other:?}"),
    }
}

/// `EXTENDS Randomization, Json, Toolbox` loads TLC's standard modules without
/// a file, and an operator tla-rs does not implement fails naming itself
/// (#227).
#[test]
fn test_randomization_json_toolbox_standard_modules() {
    match check_spec_file(Path::new(
        "test_cases/should_pass/standard_modules/standard_modules_extended.tla",
    )) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("standard_modules_extended.tla should pass, got: {other:?}"),
    }
    for (name, expected) in [
        (
            "random_subset_unsupported",
            "Randomization!RandomSubset is not supported",
        ),
        ("to_json_unsupported", "Json!ToJson is not supported"),
    ] {
        let path = format!("test_cases/should_error/standard_modules/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::InvariantError(e, ..) => {
                assert!(e.to_string().contains(expected), "{name}: got: {e}")
            }
            other => panic!("{name} should fail with {expected}, got: {other:?}"),
        }
    }
}

/// `EXTENDS TLCExt` loads TLC's standard module without a file, also in a
/// constant module: `AssertEq`, `TLCNoOp` and `TLCCache` have TLC's meaning,
/// and an operator tla-rs does not implement, such as `TLCFP`, fails naming
/// itself (#220).
#[test]
fn test_tlcext_standard_module() {
    match check_spec_file(Path::new(
        "test_cases/should_pass/tlcext/tlcext_operators.tla",
    )) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("tlcext_operators.tla should pass, got: {other:?}"),
    }
    match check_spec_file(Path::new("test_cases/should_pass/tlcext/tlcext_assume.tla")) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 0),
        other => panic!("a constant module extending TLCExt checks its ASSUMEs, got: {other:?}"),
    }
    match check_spec_file(Path::new(
        "test_cases/should_violate/tlcext/tlcext_assert_eq.tla",
    )) {
        CheckResult::InvariantViolation(cex, _) => {
            let x = cex.trace.last().and_then(|s| s.values.first());
            assert_eq!(x, Some(&Value::Int(2)));
        }
        other => panic!("AssertEq(x, x % 2) fails at x = 2, got: {other:?}"),
    }
    match check_spec_file(Path::new(
        "test_cases/should_error/tlcext/tlcext_unsupported.tla",
    )) {
        CheckResult::InvariantError(e, ..) => assert!(
            e.to_string().contains("TLCExt!TLCFP is not supported"),
            "got: {e}"
        ),
        other => panic!("TLCFP should fail naming itself, got: {other:?}"),
    }
}

/// The operators TLC evaluates through CommunityModules' Java overrides, which
/// enumerate `Seq(S)`, `[STRING -> STRING]` or `Int` in their TLA+ definitions,
/// are evaluated natively when they are defined in modules named `Graphs`,
/// `UndirectedGraphs` and `IOUtils`, and agree with finite reference definitions;
/// a module of another name keeps its own `AreConnectedIn` (TLC with
/// `modules.jar`: 64, 48 and 4 distinct states). `atoi` reads the decimal digits
/// of any script `Integer.parseInt` reads (TLC: 5 distinct states). The checks
/// an override makes before it reads the edges come first, so an edge it cannot
/// compare does not matter to them (TLC: 1 distinct state) (#221).
#[test]
fn test_community_module_overrides() {
    for (path, distinct) in [
        (
            "test_cases/should_pass/community_overrides/community_graphs.tla",
            64,
        ),
        (
            "test_cases/should_pass/community_overrides/community_undirected_graphs.tla",
            48,
        ),
        (
            "test_cases/should_pass/community_overrides/community_ioutils.tla",
            4,
        ),
        (
            "test_cases/should_pass/community_overrides/community_atoi_digits.tla",
            5,
        ),
        (
            "test_cases/should_pass/community_overrides/community_graphs_checks_first.tla",
            1,
        ),
    ] {
        for (inference, result) in check_on_both_engines(path) {
            match result {
                CheckResult::Ok(stats) => assert_eq!(
                    stats.distinct_states, distinct,
                    "{path} inference={inference}"
                ),
                other => panic!("{path} should pass, inference={inference}, got: {other:?}"),
            }
        }
    }
}

/// A node the overrides cannot compare with the graph's nodes is TLC's error, as
/// `SetEnumValue.member` raises it, not FALSE (#221).
#[test]
fn test_community_module_override_incomparable_node() {
    let path = "test_cases/should_error/community_overrides/community_graphs_incomparable.tla";
    for (inference, result) in check_on_both_engines(path) {
        match result {
            CheckResult::InvariantError(e, ..) => assert!(
                e.to_string()
                    .contains("Attempted to check equality of integer 1 with non-integer"),
                "inference={inference}, got: {e}"
            ),
            other => panic!("{path} should fail, inference={inference}, got: {other:?}"),
        }
    }
}

/// The CommunityModules ship with tla-rs: a spec extends them with no file next
/// to it, and the folds, `SetToSeq` and `Contains` have the values of TLC's Java
/// overrides (TLC with `modules.jar`: 16 distinct states). A `SequencesExt.tla`
/// next to the spec takes precedence over the shipped one (TLC: 3 distinct
/// states); a module header in a comment or a string does not hide the shipped
/// one (TLC: 1 distinct state). `DyadicRationals`' `Reduce` divides by the
/// greatest common divisor as TLC's override does, negative numerators
/// included, where the module's definition finds no divisor of `-2` (TLC: 1
/// distinct state) (#221).
#[test]
fn test_community_modules_shipped() {
    for (path, distinct) in [
        (
            "test_cases/should_pass/community_modules/community_bundled.tla",
            16,
        ),
        (
            "test_cases/should_pass/community_modules/local_copy/community_local_copy.tla",
            3,
        ),
        (
            "test_cases/should_pass/community_modules/commented_header/community_commented_header.tla",
            1,
        ),
        (
            "test_cases/should_pass/community_modules/community_dyadic.tla",
            1,
        ),
    ] {
        for (inference, result) in check_on_both_engines(path) {
            match result {
                CheckResult::Ok(stats) => assert_eq!(
                    stats.distinct_states, distinct,
                    "{path} inference={inference}"
                ),
                other => panic!("{path} should pass, inference={inference}, got: {other:?}"),
            }
        }
    }
}

/// A nested module shadows a shipped module of the same name, as a file next to
/// the spec does: an unnamed and a named `INSTANCE` of it read the nested
/// definitions (TLC: 1 distinct state in each) (#221). The shadowing holds in the
/// module that nests it, not only in the root: a spec extending a module whose
/// `INSTANCE SequencesExt` names its nested module does not see the shipped
/// `Front` (TLC: "Unknown operator: `Front'").
#[test]
fn test_community_module_shadowed_by_nested_module() {
    for name in ["community_nested_unnamed", "community_nested_named"] {
        let path = format!("test_cases/should_pass/community_modules/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            match result {
                CheckResult::Ok(stats) => {
                    assert_eq!(stats.distinct_states, 1, "{name}, inference={inference}")
                }
                other => panic!("{name} should pass, inference={inference}, got: {other:?}"),
            }
        }
    }
    let extended = "test_cases/should_error/community_modules/nested_in_extended/community_nested_extended.tla";
    for (inference, result) in check_on_both_engines(extended) {
        match result {
            CheckResult::InitError(e, _) => assert!(
                e.to_string().contains("Front"),
                "inference={inference}, got: {e}"
            ),
            CheckResult::NoInitialStates if inference => {}
            other => panic!("{extended} should fail, inference={inference}, got: {other:?}"),
        }
    }
}

fn tla_output(path: &str) -> std::process::Output {
    std::process::Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(path)
        .output()
        .expect("the tla binary runs")
}

/// Checks each fixture of `directory` with TLC's distinct state count.
fn assert_fixtures_pass(directory: &str, cases: &[(&str, usize)]) {
    for (name, states) in cases {
        let path = format!("test_cases/should_pass/{directory}/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            match result {
                CheckResult::Ok(stats) => {
                    assert_eq!(
                        stats.distinct_states, *states,
                        "{name}, inference={inference}"
                    )
                }
                other => panic!("{name} should pass, inference={inference}, got: {other:?}"),
            }
        }
    }
}

/// A module nested in another is a module of its own, which sees what is
/// declared before it and is reached only through an `INSTANCE` or an `EXTENDS`
/// (#605): with substitutions, parameters, in a `LET`, from a sibling or a
/// deeper module (`NestedScopes`), in a module instanced with its variables
/// mapped (`NestedMapped`), through an `EXTENDS` of the module around it
/// (`NestedExtended`), before a file of its name (`NestedBesideFile`), as a
/// refinement (`NestedRefinement`), with a cfg replacement of a definition around
/// it (`NestedReplaced`). Its declarations, `ASSUME`s and definitions are not
/// those of the module around it (`NestedUnused`), and constant sets and functions of
/// one name in two modules, or of two instances of one, keep their own values
/// (`NestedConstants`). TLC gives these state counts,
/// except for a nested module only a `LET` instances (`NestedLetOnly`), which it
/// rejects as defined twice.
#[test]
fn test_should_pass_nested_modules() {
    assert_fixtures_pass(
        "nested_modules",
        &[
            ("NestedScopes", 3),
            ("NestedMapped", 3),
            ("NestedExtended", 3),
            ("NestedBesideFile", 3),
            ("NestedRefinement", 3),
            ("NestedReplaced", 3),
            ("NestedUnused", 3),
            ("NestedUnnamed", 1),
            ("NestedLetOnly", 2),
            ("NestedConstants", 5),
        ],
    );
}

/// What a nested module sees, by the rules of SANY (#605). It uses the names of
/// its own `EXTENDS` and `INSTANCE` before the module around it imports the same
/// ones (`NestedOwnImports`). An `INSTANCE` shows definitions only: a name that
/// the instanced module declares or defines `LOCAL` stays the one around it
/// (`NestedInstancedNames`), also where another module has instanced it `LOCAL`
/// before (`NestedAfterLocalImport`). A name that the module around it imports
/// reaches a nested module instanced by its sibling (`NestedSiblingImport`), and
/// those of an extended module reach its nested modules when they are `LOCAL`
/// (`NestedLocalNames`). A module nested in an extended one can be extended,
/// before a file of its name (`NestedExtendedTogether`). A cfg replacement can
/// name a module only an unused nested one imports (`NestedUnusedReplacement`),
/// and reaches a nested module that takes the operator from around it, not one
/// that extends another definition of it (`NestedReplacement`). TLC gives these
/// state counts.
#[test]
fn test_should_pass_names_a_nested_module_sees() {
    assert_fixtures_pass(
        "nested_modules",
        &[
            ("NestedOwnImports", 3),
            ("NestedInstancedNames", 3),
            ("NestedAfterLocalImport", 3),
            ("NestedSiblingImport", 3),
            ("NestedLocalNames", 3),
            ("NestedExtendedTogether", 3),
            ("NestedUnusedReplacement", 3),
            ("NestedReplacement", 3),
        ],
    );
}

/// The definitions of the root do not stand in for the names a nested module sees
/// of the module around it, which would hide the violations TLC reports (#605).
#[test]
fn test_should_violate_names_a_nested_module_sees() {
    for (name, length) in [
        ("NestedInstancedNamesViolated", 2),
        ("NestedSiblingImportViolated", 1),
    ] {
        let path = format!("test_cases/should_violate/nested_modules/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            match result {
                CheckResult::InvariantViolation(counterexample, _) => assert_eq!(
                    counterexample.trace.len(),
                    length,
                    "{name}, inference={inference}"
                ),
                other => {
                    panic!("{name}, inference={inference}: TLC reports a violation, got: {other:?}")
                }
            }
        }
    }
}

/// A nested module sees the variables around it, but one it does not use does not
/// make `WITH y <- x` more than a renaming, so the legacy engine applies its
/// fairness, of a named and of an unnamed instance. When the module uses `x`, its
/// `ENABLED` binds `y` and `x` apart: TLC reports `Live` violated.
#[test]
fn test_fairness_of_a_nested_module() {
    for config in ["NestedFairness", "NestedFairnessUnnamed"] {
        for engine in ["tableau", "legacy"] {
            let output = std::process::Command::new(env!("CARGO_BIN_EXE_tla"))
                .arg("test_cases/should_pass/nested_modules/NestedFairness.tla")
                .arg("--config")
                .arg(format!(
                    "test_cases/should_pass/nested_modules/{config}.cfg"
                ))
                .args(["--liveness-engine", engine])
                .output()
                .expect("the tla binary runs");
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(output.status.success(), "{config}, {engine}: {stderr}");
        }
    }
    let shared = tla_output("test_cases/should_violate/nested_modules/NestedFairnessShared.tla");
    assert_eq!(shared.status.code(), Some(13));
}

/// A name that only a nested module defines or imports is not in scope in the
/// module around it, a module instanced without a name does not show the modules
/// nested in it, a nested module does not show a name that its `INSTANCE` brings
/// in and the module around it already has, and a nested module cannot define a name again that the module
/// around it defines before (#605). SANY rejects each.
#[test]
fn test_should_error_nested_module_names_out_of_scope() {
    let cases = [
        ("NestedDefinitionLeaks", "undefined variable `Foo`"),
        ("NestedImportLeaks", "undefined variable `Ten`"),
        ("NestedInstanceLeaks", "instance J not found"),
        ("NestedThroughInstance", "instance I not found"),
        ("NestedRedefinition", "multiple definitions of `Foo`"),
        ("NestedImportHidden", "operator Foo not found in instance I"),
    ];
    for (name, expected) in cases {
        let path = format!("test_cases/should_error/nested_modules/{name}.tla");
        let output = tla_output(&path);
        assert!(!output.status.success(), "{name} should fail");
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            stderr.contains(expected) || stdout.contains(expected),
            "{name}: {stdout}{stderr}"
        );
    }
}

/// A name that an unnamed `INSTANCE` brings in is in scope after it only: a use
/// of it before, in the root or in a module it extends or instances, is SANY's
/// "Unknown operator" (#605), also where a module it extends has the name by a
/// `LOCAL INSTANCE`.
#[test]
fn test_should_error_use_before_unnamed_instance() {
    let cases = [
        ("EarlyName", "the definition of `Early` uses `Ten` before"),
        ("EarlyOperator", "the definition of `Early` uses `F` before"),
        ("EarlyInfix", "the definition of `Early` uses `++` before"),
        ("EarlyInstance", "the definition of `Early` uses `K` before"),
        ("EarlyAssume", "an ASSUME uses `Ten` before"),
        (
            "EarlyWith",
            "an INSTANCE of OrderParameter uses `Ten` before",
        ),
        (
            "EarlyLet",
            "an INSTANCE of OrderParameter uses `Ten` before",
        ),
        ("EarlyNested", "the definition of `Early` uses `Ten` before"),
        (
            "EarlyExtended",
            "the definition of `Early` uses `Ten` before",
        ),
        ("EarlyNamed", "the definition of `Early` uses `Ten` before"),
        (
            "EarlyAfterLocal",
            "the definition of `Early` uses `Ten` before",
        ),
        (
            "EarlyUnnamed",
            "the definition of `Early` uses `Ten` before",
        ),
    ];
    for (name, expected) in cases {
        let path = format!("test_cases/should_error/instance_order/{name}.tla");
        let output = tla_output(&path);
        assert_eq!(output.status.code(), Some(150), "{name}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains(expected), "{name}: {stderr}");
    }
}

/// A use after the `INSTANCE`, of a name another import before it provides, of a
/// bound name, or that a cfg substitution puts in place of an earlier definition
/// is in scope (#605).
#[test]
fn test_should_pass_use_after_unnamed_instance() {
    assert_fixtures_pass(
        "instance_order",
        &[("OrderedUses", 3), ("OrderReplacement", 3)],
    );
}

/// A module's own named instance comes before one of the same name that its
/// `INSTANCE` brings in (`OwnInstanceFirst`), and a name around a nested module
/// before the one of its own `INSTANCE` (`AroundBeforeImport`), as in SANY. A
/// parameter of a named instance is not the definition of its name that a later
/// `INSTANCE` brings in (`ParameterBeforeImport`).
#[test]
fn test_should_pass_own_name_before_an_imported_one() {
    assert_fixtures_pass(
        "instance_order",
        &[
            ("OwnInstanceFirst", 3),
            ("AroundBeforeImport", 3),
            ("ParameterBeforeImport", 3),
        ],
    );
}

/// A module that extends one of two modules defining the same name uses that
/// definition, whatever else the root extends: TLC reports the violation, and
/// the state count.
#[test]
fn test_same_name_in_two_imported_modules() {
    assert_fixtures_pass("same_name_imports", &[("SameNameCopies", 1)]);
    let path = "test_cases/should_violate/same_name_imports/SameNameViolated.tla";
    for (inference, result) in check_on_both_engines(path) {
        match result {
            CheckResult::InvariantViolation(counterexample, _) => {
                assert_eq!(counterexample.trace.len(), 3, "inference={inference}")
            }
            other => panic!("inference={inference}: TLC reports a violation, got: {other:?}"),
        }
    }
}

/// A named instance declared in a module instanced without a name is in scope
/// where that `INSTANCE` is, with its substitutions applied (#592).
#[test]
fn test_should_pass_named_instance_of_unnamed_instance() {
    assert_fixtures_pass("instance_named_import", &[("UnnamedNested", 3)]);
}

/// `CopiesNet` imports `CopiesNode` and declares `P(k) == INSTANCE CopiesNode
/// WITH ...`: the instance `L` that `CopiesNode` declares has the substitutions
/// of `P(k)` in `P(k)!Val`, and those of the import in `Val` (#592).
#[test]
fn test_should_pass_two_copies_of_a_module_behind_an_unnamed_instance() {
    assert_fixtures_pass("instance_named_import", &[("UnnamedCopies", 9)]);
}

/// The argument `N!D` of `N!R(N!D)!NotOneToThree` reads the root's `x`, which
/// the bound `x` of the instanced module does not hide.
#[test]
fn test_should_pass_path_as_an_instance_argument() {
    assert_fixtures_pass("instance_named_import", &[("ArgumentPath", 1)]);
}

/// A module that declares a constant `oplus` keeps its own infix `\oplus` in the
/// `WITH` of its instances, whatever the module that instances it defines.
#[test]
fn test_should_pass_infix_operator_named_like_a_constant() {
    assert_fixtures_pass("instance_named_import", &[("InfixAndConstant", 1)]);
}

/// A nested module keeps the infix operator it takes from around it, whatever
/// the root defines as `##`.
#[test]
fn test_should_pass_infix_operator_of_a_nested_module() {
    assert_fixtures_pass("nested_modules", &[("NestedOperators", 1)]);
}

/// A nested module that declares the constant `_\oplus_` uses its own, not the
/// `\oplus` that an `INSTANCE` written after it brings into the module around it.
#[test]
fn test_should_pass_infix_constant_of_a_nested_module() {
    assert_fixtures_pass("nested_modules", &[("NestedInfixConstant", 1)]);
}

/// A nested module that declares the constant `oplus` still takes the operator `\oplus`
/// from the module around it, which writes, extends or instances it, and not the root's.
#[test]
fn test_should_pass_infix_operator_beside_a_constant_of_a_nested_module() {
    assert_fixtures_pass("nested_modules", &[("InfixBesideConstant", 1)]);
}

/// The parameter `Q` of `R(Q) == INSTANCE Inner` does not take the place of the
/// root's instance `Q`, by which `##` is known in the module of `R`.
#[test]
fn test_should_pass_parameter_named_like_an_instance() {
    assert_fixtures_pass("nested_modules", &[("ParameterNamedLikeInstance", 1)]);
}

/// A module sees the named instances of what it instances `LOCAL`, and theirs
/// (`L!Deep!C`), whether it is extended, instanced or nested (#592).
#[test]
fn test_should_pass_paths_through_a_local_instance() {
    assert_fixtures_pass("instance_named_import", &[("LocalInstancePaths", 3)]);
}

/// Under `Set <- [Base] Def`, `L!J!Set` through a `LET L == INSTANCE` shows the
/// written `Set`, as TLC does, while `L!UseJ`, whose body uses `J!Set`, sees the
/// replacement, at any depth (#558).
#[test]
fn test_should_pass_replaced_definition_through_a_nested_let_instance() {
    assert_fixtures_pass("let_instance_replaced", &[("LetNestedWritten", 3)]);
}

/// A CommunityModules operator TLC computes only in Java fails with a message
/// naming it, not with the value of its placeholder TLA+ definition
/// (`CSVRecords == CHOOSE n : n \in Nat`) (#221).
#[test]
fn test_community_module_unsupported_operator() {
    let path = "test_cases/should_error/community_modules/community_unsupported.tla";
    for (inference, result) in check_on_both_engines(path) {
        match result {
            CheckResult::InitError(e, _) => assert!(
                e.to_string()
                    .contains("CSV!CSVRecords is not supported by tla-rs"),
                "inference={inference}, got: {e}"
            ),
            other => panic!("{path} should fail, inference={inference}, got: {other:?}"),
        }
    }
}

/// `Contains` evaluates its element even for the empty sequence, as TLC's
/// override does, so the failing argument is an error in the state where
/// `x = 2` (TLC: error in the third state) (#221).
#[test]
fn test_community_module_contains_evaluates_both_arguments() {
    let path = "test_cases/should_error/community_modules/community_contains_strict.tla";
    for (inference, result) in check_on_both_engines(path) {
        match result {
            CheckResult::InvariantError(e, trace, ..) => {
                assert!(
                    e.to_string().contains("CHOOSE"),
                    "inference={inference}, got: {e}"
                );
                assert_eq!(trace.len(), 3, "inference={inference}");
            }
            other => panic!("{path} should fail, inference={inference}, got: {other:?}"),
        }
    }
}

/// `TLCExt!Trace` is the path from an initial state to the state evaluated: in
/// the next-state relation the state expanded, in an invariant the successor
/// checked, also when invariants are checked as successors are generated. `h`
/// records the length of the path to the predecessor, so the state space
/// depends on it (TLC: 23 distinct states for both) (#220).
#[test]
fn test_tlcext_trace() {
    for path in [
        "test_cases/should_pass/tlcext/tlcext_trace_history.tla",
        "test_cases/should_pass/tlcext/tlcext_trace_observed.tla",
    ] {
        for (inference, result) in check_on_both_engines(path) {
            match result {
                CheckResult::Ok(stats) => {
                    assert_eq!(stats.distinct_states, 23, "{path} inference={inference}")
                }
                other => panic!("{path} should pass, inference={inference}, got: {other:?}"),
            }
        }
    }
}

/// `TLCExt!Trace` in `Init` before every variable is assigned fails as in TLC
/// (#220).
#[test]
fn test_tlcext_trace_in_init_before_assignment() {
    match check_spec_file(Path::new("test_cases/should_error/tlcext/tlcext_trace.tla")) {
        CheckResult::InitError(e, _) => assert!(
            e.to_string()
                .contains("the state is not completely specified yet (variable h undefined)"),
            "got: {e}"
        ),
        other => panic!("Trace reads the unassigned h, got: {other:?}"),
    }
}

/// `Trace` read through an operator of a static instance is the path of the
/// root spec's states, records of its variables (TLC: 4 distinct states) (#220).
#[test]
fn test_tlcext_trace_through_instance() {
    let path = "test_cases/should_pass/tlcext/tlcext_trace_instance.tla";
    for (inference, result) in check_on_both_engines(path) {
        match result {
            CheckResult::Ok(stats) => {
                assert_eq!(stats.distinct_states, 4, "inference={inference}")
            }
            other => panic!("{path} should pass, inference={inference}, got: {other:?}"),
        }
    }
}

/// A fairness action that reads `Trace` is evaluated during liveness checking
/// with the path to the state it is evaluated at, as in the state search: `Climb`
/// stays enabled and the property holds (TLC: 4 distinct states), also when only
/// a fairness constraint reads `Trace` (TLC: 3 distinct states) (#220).
#[test]
fn test_tlcext_trace_in_fairness() {
    for (path, distinct) in [
        ("test_cases/should_pass/tlcext/tlcext_trace_fairness.tla", 4),
        (
            "test_cases/should_pass/tlcext/tlcext_trace_fairness_only.tla",
            3,
        ),
    ] {
        for engine in [
            tla_checker::checker::LivenessEngine::Tableau,
            tla_checker::checker::LivenessEngine::Legacy,
        ] {
            let config = CheckerConfig {
                liveness_engine: engine,
                ..Default::default()
            };
            match check_spec_file_with_config(Path::new(path), config) {
                CheckResult::Ok(stats) => {
                    assert_eq!(stats.distinct_states, distinct, "{path} {engine:?}")
                }
                other => panic!("{path} {engine:?}: should pass, got: {other:?}"),
            }
        }
    }
}

/// Evaluating `Trace` under `SYMMETRY` fails, wherever it is reached (directly,
/// through a parameterized instance, or through an operator passed as an
/// argument): tla-rs evaluates the stored representative, and no path both ends
/// there and starts in an initial state once a renaming happened, where TLC (4
/// and 3 distinct states) evaluates the state it reached (#220).
#[test]
fn test_tlcext_trace_under_symmetry() {
    for path in [
        "test_cases/should_error/tlcext/tlcext_trace_symmetry.tla",
        "test_cases/should_error/tlcext/tlcext_trace_symmetry_instance.tla",
        "test_cases/should_error/tlcext/tlcext_trace_symmetry_operator_argument.tla",
    ] {
        for (inference, result) in check_on_both_engines(path) {
            match result {
                CheckResult::InvariantError(e, ..) => assert!(
                    e.to_string()
                        .contains("TLCExt!Trace cannot be used with SYMMETRY"),
                    "{path} inference={inference}, got: {e}"
                ),
                other => panic!(
                    "{path} inference={inference}: Trace with SYMMETRY fails, got: {other:?}"
                ),
            }
        }
    }
}

/// `Trace` read in the next state (`Depth'`) ends with the successor after the
/// state expanded, and `Trace` read through an operator passed to an instance's
/// operator is the path too (TLC: 4 distinct states each) (#220).
#[test]
fn test_tlcext_trace_primed_and_as_operator_argument() {
    for path in [
        "test_cases/should_pass/tlcext/tlcext_trace_primed.tla",
        "test_cases/should_pass/tlcext/tlcext_trace_operator_argument.tla",
    ] {
        for (inference, result) in check_on_both_engines(path) {
            match result {
                CheckResult::Ok(stats) => {
                    assert_eq!(stats.distinct_states, 4, "{path} inference={inference}")
                }
                other => panic!("{path} should pass, inference={inference}, got: {other:?}"),
            }
        }
    }
}

/// A spec under `SYMMETRY` that never evaluates `Trace` runs, even when it calls
/// an operator of a parameterized instance or extends `TLCExt` (TLC: 3
/// distinct states) (#220).
#[test]
fn test_tlcext_symmetry_without_trace() {
    for path in [
        "test_cases/should_pass/tlcext/tlcext_symmetry_instance.tla",
        "test_cases/should_pass/tlcext/tlcext_symmetry_instance_tlcext.tla",
    ] {
        for (inference, result) in check_on_both_engines(path) {
            match result {
                CheckResult::Ok(stats) => {
                    assert_eq!(stats.distinct_states, 3, "{path} inference={inference}")
                }
                other => panic!("{path} should pass, inference={inference}, got: {other:?}"),
            }
        }
    }
}

/// `Trace` in a disjunct of `Init` reached before every variable is assigned
/// fails as in TLC, under both engines, instead of dropping the disjunct (#220).
#[test]
fn test_tlcext_trace_in_init_disjunct() {
    for path in [
        "test_cases/should_error/tlcext/tlcext_trace_init_disjunct.tla",
        "test_cases/should_error/tlcext/tlcext_trace.tla",
    ] {
        for (inference, result) in check_on_both_engines(path) {
            match result {
                CheckResult::InitError(e, _) => assert!(
                    e.to_string().contains(
                        "the state is not completely specified yet (variable h undefined)"
                    ),
                    "{path} inference={inference}, got: {e}"
                ),
                other => panic!(
                    "{path} inference={inference}: Trace reads the unassigned h, got: {other:?}"
                ),
            }
        }
    }
}

/// `TLCGetOrDefault` of a negative register fails as TLC's array access does.
#[test]
fn test_tlcext_get_or_default_negative_register() {
    let path = "test_cases/should_error/tlcext/tlcext_get_or_default_negative.tla";
    for (inference, result) in check_on_both_engines(path) {
        match result {
            CheckResult::InitError(e, _) => assert!(
                e.to_string().contains("Index -1 out of bounds"),
                "inference={inference}, got: {e}"
            ),
            other => panic!("inference={inference}: register -1 does not exist, got: {other:?}"),
        }
    }
}

/// `TLCGetOrDefault` reads a register or falls back to its default,
/// `TLCGetAndSet` returns the old value and stores `Op(old, val)`, and
/// `TLCDefer` never evaluates its argument when model checking (TLC: 8
/// distinct states); `TLCModelValue("p1")` is the model value `p1`, equal to
/// the cfg's model value of that name (TLC: 3 distinct states) (#220).
#[test]
fn test_tlcext_registers_and_model_values() {
    for (path, distinct) in [
        ("test_cases/should_pass/tlcext/tlcext_registers.tla", 8),
        ("test_cases/should_pass/tlcext/tlcext_model_value.tla", 3),
    ] {
        for (inference, result) in check_on_both_engines(path) {
            match result {
                CheckResult::Ok(stats) => {
                    assert_eq!(
                        stats.distinct_states, distinct,
                        "{path} inference={inference}"
                    )
                }
                other => panic!("{path} should pass, inference={inference}, got: {other:?}"),
            }
        }
    }
}

/// An undefined name in an unused argument is still an error (#296), as SANY
/// rejects it wherever it is.
#[test]
fn test_should_error_lazy_undefined_argument() {
    let path = Path::new("test_cases/should_error/lazy_undefined_argument.tla");
    match check_spec_file(path) {
        CheckResult::InvariantError(e, ..) => {
            assert!(e.to_string().contains("Undefinedd"), "got: {e}")
        }
        other => panic!("Undefinedd is not defined, got: {other:?}"),
    }
}

/// A failing argument that calls a `LET` operator of the caller is not deferred
/// (#296): the operator reads the caller's `z` when called, where the callee's
/// `\A z` would rebind it, so the division by zero is reported now, as in TLC.
#[test]
fn test_should_error_lazy_argument_let_operator() {
    let path = Path::new("test_cases/should_error/lazy_argument_let_operator.tla");
    match check_spec_file(path) {
        CheckResult::InvariantError(e, ..) => {
            assert!(e.to_string().contains("division by zero"), "got: {e}")
        }
        other => panic!("G(1) divides by the caller's z = 0, got: {other:?}"),
    }
}

/// A deferred argument reading a state variable is closed over its value (#296):
/// the instanced module's `\A x` does not capture the caller's `x`, as in TLC.
#[test]
fn test_should_error_lazy_argument_instance_binder() {
    let path = Path::new(
        "test_cases/should_error/lazy_argument_instance_binder/lazy_argument_instance_binder.tla",
    );
    match check_spec_file(path) {
        CheckResult::InvariantError(e, ..) => {
            assert!(e.to_string().contains("division by zero"), "got: {e}")
        }
        other => panic!("1 \\div x with the caller's x = 0, got: {other:?}"),
    }
}

/// A failing argument that calls a `LET` operator of the caller is not deferred
/// (#296), so the callee's own `LET G` cannot shadow it: the division by zero of
/// the caller's `G` is reported, as in TLC.
#[test]
fn test_should_error_lazy_argument_let_shadowed() {
    let path = Path::new("test_cases/should_error/lazy_argument_let_shadowed.tla");
    match check_spec_file(path) {
        CheckResult::InvariantError(e, ..) => {
            assert!(e.to_string().contains("division by zero"), "got: {e}")
        }
        other => panic!("the caller's G divides by 0, got: {other:?}"),
    }
}

/// A primed failing argument of an instance call is not deferred (#296): it keeps
/// the state variable `x` as a name, which the instance's `\A x` would bind.
#[test]
fn test_should_error_lazy_primed_instance_binder() {
    let path = Path::new(
        "test_cases/should_error/lazy_primed_instance_binder/lazy_primed_instance_binder.tla",
    );
    match check_spec_file_allow_deadlock(path) {
        CheckResult::NextError(e, ..) => {
            assert!(e.to_string().contains("division by zero"), "got: {e}")
        }
        other => panic!("1 \\div 0 when x' = 1 - x, got: {other:?}"),
    }
}

/// A failing primed argument that calls a definition is substituted, as before
/// (#296): `Half(6 \div x')` is used only when `x' = 1`, so the check passes, as
/// in TLC, where an error raised at the call would stop it.
#[test]
fn test_should_pass_lazy_primed_argument_calls_definition() {
    let path = Path::new("test_cases/should_pass/lazy_primed_argument_calls_definition.tla");
    match check_spec_file_allow_deadlock(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("Half(6 \\div x') is unused when x' = 0, got: {other:?}"),
    }
}

/// The same argument, used by the body, is still an error (#296).
#[test]
fn test_should_error_lazy_used_argument() {
    let path = Path::new("test_cases/should_error/lazy_used_argument.tla");
    match check_spec_file(path) {
        CheckResult::InvariantError(e, ..) => {
            assert!(e.to_string().contains("division by zero"), "got: {e}")
        }
        other => panic!("7 \\div 0 is used, got: {other:?}"),
    }
}

/// A conjunct left of a quantifier body's first token, with no enclosing junction
/// list, still belongs to the body (#229), as in TLC: 4 states, where `p` used to
/// be out of scope there.
#[test]
fn test_should_pass_quantifier_body_left_bullet() {
    let path = Path::new("test_cases/should_pass/quantifier_body_left_bullet.tla");
    match check_spec_file_allow_deadlock(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4),
        other => panic!("quantifier_body_left_bullet.tla should pass, got: {other:?}"),
    }
}

/// The same with a disjunct (#201): `C(t)` is inside `\E t`, so `n` reaches 4
/// through `B(1)` and `B(2)`, and `Inv` is violated as TLC reports.
#[test]
fn test_should_violate_quantifier_body_left_disjunct() {
    let path = Path::new("test_cases/should_violate/quantifier_body_left_disjunct.tla");
    assert!(
        matches!(
            check_spec_file_allow_deadlock(path),
            CheckResult::InvariantViolation(..)
        ),
        "C(t) is in the body of \\E t"
    );
}

/// An indented header after such text opens the module too (#204), as in SANY.
#[test]
fn test_should_pass_module_preamble_indented() {
    let path = Path::new("test_cases/should_pass/module_preamble_indented.tla");
    assert!(
        matches!(check_spec_file_allow_deadlock(path), CheckResult::Ok(_)),
        "the indented ---- MODULE line opens the module"
    );
}

/// Text before the line that opens the module is ignored (#204), as SANY does.
#[test]
fn test_should_pass_module_preamble() {
    let path = Path::new("test_cases/should_pass/module_preamble.tla");
    assert!(
        matches!(check_spec_file_allow_deadlock(path), CheckResult::Ok(_)),
        "the prose before ---- MODULE is not part of the module"
    );
}

/// Block comments nest, as in SANY (#203): the `====` inside the outer comment
/// does not end the module, so `InvSmall` is checked and violated, as in TLC.
#[test]
fn test_should_violate_nested_comment() {
    let path = Path::new("test_cases/should_violate/nested_comment.tla");
    assert!(
        matches!(check_spec_file(path), CheckResult::InvariantViolation(..)),
        "InvSmall after the nested comment is checked"
    );
}

/// A constant module (no variables, no Init or Next) is checked by its ASSUMEs
/// alone, as in TLC (#215).
#[test]
fn test_should_pass_constant_module() {
    let path = Path::new("test_cases/should_pass/constant_module/constant_module.tla");
    assert!(
        matches!(check_spec_file(path), CheckResult::Ok(_)),
        "ASSUME N > 0 holds for N = 4"
    );
}

/// A false ASSUME in a constant module is still reported (#215).
#[test]
fn test_should_error_constant_module_false_assume() {
    let path = Path::new(
        "test_cases/should_error/constant_module_false_assume/constant_module_false_assume.tla",
    );
    assert!(
        matches!(
            check_spec_file(path),
            CheckResult::PrepareError(PrepareSpecError::AssumeViolation(0))
        ),
        "ASSUME N > 0 is false for N = 0"
    );
}

/// The error applying the cfg of the fixture `path` gives, if any.
fn cfg_error(path: &Path) -> Option<String> {
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let mut spec = parse(&input).expect("the fixture parses");
    tla_checker::modules::merge_extended_declarations(&mut spec, path).expect("modules load");
    let cfg_input = fs::read_to_string(path.with_extension("cfg")).expect("failed to read cfg");
    let tlc_cfg = parse_cfg(&cfg_input).expect("failed to parse cfg");
    let mut config = CheckerConfig {
        spec_path: Some(path.to_path_buf()),
        ..Default::default()
    };
    apply_config(
        &tlc_cfg,
        &mut spec,
        &mut Env::new(),
        &mut config,
        &[],
        &[],
        false,
    )
    .err()
}

/// Whether `result` is the error TLC reports (exit 151) for a condition of a
/// module without variables that is not TRUE, with `message`.
fn is_false_constant(result: &CheckResult, message: &str) -> bool {
    matches!(result, CheckResult::PrepareError(_))
        && result.exit_status(false) == tla_checker::exit_status::ExitStatus::ErrorConfigParse
        && format!("{result:?}").contains(message)
}

/// A module without variables that passes, under both engines: TLC checks its
/// ASSUMEs, finds no initial state and passes with 0 states.
#[test]
fn test_should_pass_constant_modules_with_no_state() {
    for (fixture, what) in [
        (
            "constant_module_extends_user",
            "a constant module extending a user module (#520)",
        ),
        (
            "constant_module_cfg_directives",
            "a cfg INVARIANT, CONSTRAINT, ACTION_CONSTRAINT, state-predicate PROPERTY and SYMMETRY, all TRUE (#580)",
        ),
        (
            "constant_module_init_name",
            "a definition named Init that the cfg does not name (#334)",
        ),
        (
            "constant_module_init_next_names",
            "definitions named Init and Next that the cfg does not name (#334)",
        ),
        (
            "constant_module_specification",
            "a cfg SPECIFICATION whose initial predicate is TRUE",
        ),
    ] {
        let path = format!("test_cases/should_pass/{fixture}/{fixture}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            match result {
                CheckResult::Ok(stats) => {
                    assert_eq!(stats.states_explored, 0, "{what}, inference: {inference}")
                }
                other => panic!(
                    "{what} passes with 0 states (TLC), inference: {inference}, got: {other:?}"
                ),
            }
        }
    }
}

/// A condition of a constant module TLC evaluates once is FALSE: TLC reports
/// it (exit 151), under both engines.
#[test]
fn test_should_error_constant_module_false_conditions() {
    for (fixture, expected) in [
        (
            "constant_module_invariant",
            "the invariant Limit is equal to FALSE",
        ),
        (
            "constant_module_action_constraint",
            "the action constraint AC is equal to FALSE",
        ),
        (
            "constant_module_false_constraint",
            "the constraint Fails is equal to FALSE",
        ),
        (
            "constant_module_false_property",
            "the property Fails is equal to FALSE",
        ),
        (
            "constant_module_false_specification",
            "the spec is trivially false because FALSE is false",
        ),
        (
            "constant_module_named_false_init",
            "the spec is trivially false because Init is false",
        ),
        (
            "constant_module_value_init",
            "the operator Num, which equals 7, cannot be used as a spec",
        ),
        (
            "constant_module_value_invariant",
            "the invariant Foo is equal to 4",
        ),
        (
            "constant_module_init_written_name",
            "the spec is trivially false because Zeta is false",
        ),
        (
            "constant_module_init_equal_bodies",
            "the operator Zed, which equals 7, cannot be used as a spec",
        ),
        (
            "constant_module_init_through_definition",
            "the spec is trivially false because Zeta is false",
        ),
    ] {
        let path = format!("test_cases/should_error/{fixture}/{fixture}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                is_false_constant(&result, expected),
                "{fixture}, inference: {inference}: expected {expected:?}, got {result:?}"
            );
        }
    }
}

/// An invariant of a constant module that is not a constant (it uses
/// `ENABLED`) or fails to evaluate, a `PROPERTY` that is not a Boolean, or a
/// temporal `PROPERTY` (`<>Holds`, without a `SPECIFICATION` or with one whose
/// only initial conjunct is the name of a TRUE definition, which TLC drops), is
/// kept by TLC for states the module never has, so the run lacks an initial
/// predicate (TLC: "did not specify the initial state predicate", exit 151),
/// under both engines.
#[test]
fn test_should_error_constant_module_kept_conditions() {
    for fixture in [
        "constant_module_enabled_invariant",
        "constant_module_failing_invariant",
        "constant_module_value_property",
        "constant_module_temporal_property",
        "constant_module_named_init_temporal_property",
        "constant_module_land_init_temporal_property",
        "constant_module_land_bullet_init_temporal_property",
    ] {
        let path = format!("test_cases/should_error/{fixture}/{fixture}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                matches!(
                    result,
                    CheckResult::PrepareError(PrepareSpecError::MissingInit)
                ),
                "{fixture}, inference: {inference}: got {result:?}"
            );
        }
    }
}

/// A `SPECIFICATION` of a constant module whose initial predicate has a
/// conjunct written as an expression, not a name, is searched as TLC does: the
/// conjunct is evaluated in the initial state, so a FALSE one gives no state
/// and the run passes (TLC: 0 distinct states), and a TRUE one gives the empty
/// state, whose next-state relation is evaluated (TLC: 1 distinct state), under
/// both engines. `N > 5` written inline is such a conjunct though a definition
/// `Big == N > 5` has the same body, and temporal `PROPERTY`s are checked on
/// the states of the run: `<>Holds` holds on the empty state, and `<>(1 = 2)`
/// and `[](1 = 2)` hold where there is no state.
#[test]
fn test_should_pass_constant_module_inline_init() {
    for (fixture, distinct) in [
        ("constant_module_inline_init_false", 0),
        ("constant_module_inline_init", 1),
        ("constant_module_inline_init_like_definition", 0),
        ("constant_module_temporal_property_holds", 1),
        ("constant_module_temporal_property_no_state", 0),
    ] {
        let path = format!("test_cases/should_pass/{fixture}/{fixture}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.states_explored == distinct),
                "{fixture}, inference: {inference}: TLC finds {distinct} distinct states, got {result:?}"
            );
        }
    }
}

/// A temporal `PROPERTY` of a constant module whose `SPECIFICATION` keeps an
/// initial conjunct written as an expression (`1 = 1`) is checked on the empty
/// state, as in TLC: `<>(1 = 2)` is a temporal property violation (exit 13) and
/// `[](1 = 2)` an invariant violation by the initial state (exit 12), under
/// both engines.
#[test]
fn test_should_violate_constant_module_temporal_properties() {
    let liveness = "test_cases/should_violate/constant_module_temporal_property_violated/constant_module_temporal_property_violated.tla";
    for (inference, result) in check_on_both_engines(liveness) {
        assert!(
            matches!(&result, CheckResult::LivenessViolation(violation, _) if violation.property.contains("Live")),
            "inference: {inference}: TLC reports Live violated, got {result:?}"
        );
    }
    let invariant = "test_cases/should_violate/constant_module_box_property_violated/constant_module_box_property_violated.tla";
    for (inference, result) in check_on_both_engines(invariant) {
        assert!(
            matches!(&result, CheckResult::InvariantViolation(..)),
            "inference: {inference}: TLC reports invariant Safe violated, got {result:?}"
        );
    }
}

/// A `CONSTRAINT` or `ACTION_CONSTRAINT` of a constant module that is not a
/// Boolean or fails to evaluate is ignored, as in TLC (0 states, no error),
/// under both engines.
#[test]
fn test_should_pass_constant_module_ignored_constraints() {
    let path = "test_cases/should_pass/constant_module_ignored_constraints/constant_module_ignored_constraints.tla";
    for (inference, result) in check_on_both_engines(path) {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 0),
            "inference: {inference}: TLC passes with 0 states, got {result:?}"
        );
    }
}

/// A run of a constant module with no initial state still reports the
/// `--count-satisfying` statistics, over its 0 states, and the DOT export it
/// asks for.
#[test]
fn test_should_pass_constant_module_counts_and_exports() {
    let path = Path::new(
        "test_cases/should_pass/constant_module_cfg_directives/constant_module_cfg_directives.tla",
    );
    let config = CheckerConfig {
        count_properties: vec![Arc::from("Holds")],
        export_dot_string: true,
        ..Default::default()
    };
    match check_loaded(path, config) {
        CheckResult::Ok(stats) => {
            assert!(stats.dot_graph.is_some(), "no DOT export: {stats:?}");
            let counted: Vec<_> = stats
                .property_stats
                .iter()
                .map(|counted| (counted.name.as_ref(), counted.satisfied, counted.violated))
                .collect();
            assert_eq!(counted, [("Holds", 0, 0)], "{stats:?}");
        }
        other => panic!("expected a pass with 0 states, got {other:?}"),
    }
}

/// An `ASSUME` of an extended module, or of a file named like a standard
/// module that TLC loads in its place, is named by where it is written.
#[test]
fn test_assume_sites_name_their_module_and_line() {
    for (fixture, site) in [
        (
            "extended_false_assumption",
            "the ASSUME at line 5, col 12 of module EFABase",
        ),
        (
            "constant_module_user_bags",
            "the ASSUME at line 2, col 8 of module Bags",
        ),
    ] {
        let path = format!("test_cases/should_error/{fixture}/{fixture}.tla");
        let input = fs::read_to_string(&path).expect("failed to read spec file");
        let mut spec = parse(&input).expect("the fixture parses");
        tla_checker::modules::merge_extended_declarations(&mut spec, Path::new(&path))
            .expect("modules load");
        assert_eq!(spec.describe_assume(0), site, "{fixture}");
    }
}

/// `TLCGet("config")` has TLC's `mode`, `worker` and `deadlock` fields for a
/// single-worker breadth-first search, `deadlock` following `CHECK_DEADLOCK`
/// (TLC: no error, 0 states), under both engines.
#[test]
fn test_should_pass_tlcget_config() {
    for (inference, result) in
        check_on_both_engines("test_cases/should_pass/tlcget_config/tlcget_config.tla")
    {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 0),
            "inference: {inference}: got {result:?}"
        );
    }
}

/// A file next to the spec named like a standard module, which TLC loads in its
/// place, declares its constants: one the cfg does not assign is reported
/// missing, as TLC does ("The constant parameter Lim is not assigned a value"),
/// under both engines.
#[test]
fn test_should_error_constant_module_shadowing_unassigned() {
    let path = "test_cases/should_error/constant_module_shadowing_unassigned/constant_module_shadowing_unassigned.tla";
    for (inference, result) in check_on_both_engines(path) {
        assert!(
            matches!(
                &result,
                CheckResult::PrepareError(PrepareSpecError::MissingConstants(missing))
                    if missing.iter().any(|name| name.as_ref() == "Lim")
            ),
            "inference: {inference}: expected Lim reported missing, got {result:?}"
        );
    }
}

/// ASSUMEs are evaluated with `Nat` and `Int` infinite, as in TLC, though the
/// search bounds them: `N \in Nat` with `N = 500` in an extended module, and
/// `1000 \in Nat`, `-1000 \in Int`, `{500} \subseteq Nat`, `{500} \in SUBSET
/// Nat`, `500 \in Nat \ {0}` and `[a |-> 500] \in [a : Nat]` in the root, hold.
/// An `AXIOM`, named or not, in the root or an extended module, is not
/// evaluated, as in TLC. Both specs find TLC's 3 distinct states, under both
/// engines.
#[test]
fn test_should_pass_assumptions_tlc_evaluates() {
    for fixture in ["assume_unbounded_integers", "axiom_not_evaluated"] {
        let path = format!("test_cases/should_pass/{fixture}/{fixture}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 3),
                "{fixture}, inference: {inference}: TLC finds 3 distinct states, got {result:?}"
            );
        }
    }
}

/// The ASSUMEs of the modules a spec extends are checked, as TLC does (exit
/// 10): those of a user module, and of a file next to the spec named like a
/// standard module, which TLC loads in its place with the constants it
/// declares. An `AXIOM` is not evaluated, so the false `ASSUMPTION` after one
/// is the first assumption.
#[test]
fn test_should_error_constant_module_extended_false_assume() {
    for fixture in [
        "constant_module_extends",
        "constant_module_user_bags",
        "constant_module_extends_false_assume",
        "constant_module_shadowing_constant",
        "extended_false_assumption",
    ] {
        let path = format!("test_cases/should_error/{fixture}/{fixture}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                matches!(
                    result,
                    CheckResult::PrepareError(PrepareSpecError::AssumeViolation(0))
                ),
                "{fixture}, inference: {inference}: the extended module's ASSUME is false, got: {result:?}"
            );
        }
    }
}

/// A cfg directive a module without variables cannot have is rejected, as in
/// TLC (exit 151): INIT and NEXT name constants, and a VIEW other than a number
/// or string is a constant.
#[test]
fn test_should_error_constant_module_cfg_directives() {
    for (fixture, expected) in [
        (
            "constant_module_cfg_init",
            "the initial predicate Init cannot be a constant",
        ),
        (
            "constant_module_cfg_next",
            "the next state action Next cannot be a constant",
        ),
        (
            "constant_module_view",
            "the view function View cannot be a constant",
        ),
    ] {
        let path = format!("test_cases/should_error/{fixture}/{fixture}.tla");
        let error = cfg_error(Path::new(&path));
        assert!(
            error
                .as_deref()
                .is_some_and(|error| error.contains(expected)),
            "{fixture}: expected {expected:?}, got {error:?}"
        );
    }
}

/// `Cardinality` without `EXTENDS FiniteSets` is an unknown operator, as in SANY
/// (#192): `EXTENDS TLC` does not export it.
#[test]
fn test_should_error_cardinality_without_finitesets() {
    let path = Path::new("test_cases/should_error/cardinality_without_finitesets.tla");
    match check_spec_file(path) {
        CheckResult::PrepareError(PrepareSpecError::ModuleParse(message)) => {
            assert!(
                message.contains("Unknown operator `Cardinality`"),
                "got: {message}"
            )
        }
        other => panic!("Cardinality is not imported, got: {other:?}"),
    }
}

/// `FiniteSets` imported through a module the spec extends makes its operators
/// available, as EXTENDS is transitive (#192).
#[test]
fn test_should_pass_cardinality_through_extends() {
    let path = Path::new(
        "test_cases/should_pass/cardinality_through_extends/cardinality_through_extends.tla",
    );
    assert!(
        matches!(check_spec_file_allow_deadlock(path), CheckResult::Ok(_)),
        "Counting extends FiniteSets"
    );
}

/// A cfg value for a definition keeps the definition, with the value as its body
/// (#190): `K <- None` still finds `None`, as in TLC.
#[test]
fn test_should_pass_value_override_substitution() {
    let path = Path::new(
        "test_cases/should_pass/value_override_substitution/value_override_substitution.tla",
    );
    assert!(
        matches!(check_spec_file(path), CheckResult::Ok(_)),
        "K is the model value None"
    );
}

/// A `<-` for a definition wins over a cfg value for it, as in TLC (#190).
#[test]
fn test_should_pass_value_override_with_substitution() {
    let path = Path::new(
        "test_cases/should_pass/value_override_with_substitution/value_override_with_substitution.tla",
    );
    assert!(
        matches!(check_spec_file(path), CheckResult::Ok(_)),
        "N <- Seven makes x = 7"
    );
}

/// A cfg value replaces an operator with parameters too, as in TLC (#190):
/// `F(1)` is 3.
#[test]
fn test_should_pass_value_override_parameterized() {
    let path = Path::new(
        "test_cases/should_pass/value_override_parameterized/value_override_parameterized.tla",
    );
    assert!(
        matches!(check_spec_file(path), CheckResult::Ok(_)),
        "F = 3 makes F(1) = 3"
    );
}

/// `Cardinality` in an ASSUME without `EXTENDS FiniteSets` is an unknown
/// operator, as in SANY (#192).
#[test]
fn test_should_error_assume_cardinality_without_finitesets() {
    let path = Path::new("test_cases/should_error/assume_cardinality_without_finitesets.tla");
    match check_spec_file(path) {
        CheckResult::PrepareError(PrepareSpecError::ModuleParse(message)) => {
            assert!(
                message.contains("Unknown operator `Cardinality`"),
                "got: {message}"
            )
        }
        other => panic!("Cardinality is not imported, got: {other:?}"),
    }
}

/// A cfg value replaces a definition an unnamed INSTANCE brings in, for the
/// instanced module's own uses too, as in TLC (#190): `Twice` is 2.
#[test]
fn test_should_pass_value_override_instance() {
    let path =
        Path::new("test_cases/should_pass/value_override_instance/value_override_instance.tla");
    assert!(
        matches!(check_spec_file(path), CheckResult::Ok(_)),
        "K = 2 makes Twice = 2"
    );
}

/// A cfg value does not replace a `LOCAL` definition of an extended module,
/// which the root does not see, as in TLC (#190): `BaseVal` stays 7.
#[test]
fn test_should_violate_value_override_local() {
    let path = Path::new("test_cases/should_violate/value_override_local/value_override_local.tla");
    assert!(
        matches!(check_spec_file(path), CheckResult::InvariantViolation(..)),
        "K = 2 leaves the LOCAL K of VOLocalBase at 7, so Inv (x # 7) is violated"
    );
}

/// A cfg value replaces the definition the root sees when a later extended
/// module has a `LOCAL` one of the same name, as in TLC (#190).
#[test]
fn test_should_pass_value_override_visible() {
    let path =
        Path::new("test_cases/should_pass/value_override_visible/value_override_visible.tla");
    assert!(
        matches!(check_spec_file(path), CheckResult::Ok(_)),
        "K = 2 replaces VOVisible's K, not VOHidden's LOCAL K"
    );
}

/// A `LOCAL` infix operator whose first parameter is named `K` does not make
/// the definition `K` local (#190).
#[test]
fn test_should_pass_value_override_local_operator() {
    let path = Path::new(
        "test_cases/should_pass/value_override_local_operator/value_override_local_operator.tla",
    );
    assert!(
        matches!(check_spec_file(path), CheckResult::Ok(_)),
        "K = 2 replaces VOLocalOp's K"
    );
}

/// A cfg operator override may name a declared constant, as in TLC (#281):
/// `Base <- N` with `N = 2` makes `Base` 2.
#[test]
fn test_should_pass_constant_override_target() {
    let path =
        Path::new("test_cases/should_pass/constant_override_target/constant_override_target.tla");
    assert!(
        matches!(check_spec_file(path), CheckResult::Ok(_)),
        "Base <- N with N = 2 satisfies Inv (x = 2)"
    );
}

/// A constant that replaces a definition of an instanced module with constants of its
/// own replaces the copy the root sees, and the uses inside the module keep the written
/// body, as in TLC (#340): `Base <- N` with `N = 2` makes `Base` 2 and leaves `Val` 1.
#[test]
fn test_should_pass_constant_override_of_instanced_definition() {
    let path = Path::new(
        "test_cases/should_pass/constant_override_instanced/constant_override_instanced.tla",
    );
    let result = check_spec_file(path);
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
}

/// A constant replacing a definition takes the constant's value, so an instance
/// that substitutes the same constant name does not change it, as in TLC
/// (#281): `Base <- N` with `N = 2` makes both `Val` and `I!Val` 2.
#[test]
fn test_should_pass_constant_override_extended_and_instanced() {
    let path = Path::new(
        "test_cases/should_pass/constant_override_extended_and_instanced/constant_override_extended_and_instanced.tla",
    );
    let result = check_spec_file(path);
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
}

/// A built-in may be replaced by a constant, as in TLC (#281): `Nat <- N` with
/// `N = {1, 2}` makes `x \in Nat` choose 1 or 2, violating `x = 0`.
#[test]
fn test_should_violate_constant_override_builtin() {
    let path = Path::new("test_cases/should_violate/constant_override_builtin.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InvariantViolation(..)),
        "got: {result:?}"
    );
}

/// When the cfg assigns the target constant twice, the override takes the last
/// value, as the constant does (#281): `Base` is 3, so `x \in 1..Base` gives 3
/// states.
#[test]
fn test_should_pass_constant_override_last_value() {
    let path = Path::new("test_cases/should_pass/constant_override_last_value.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("got: {other:?}"),
    }
}

/// A VIEW replaced by a constant is a constant view, which TLC rejects (#281).
#[test]
fn test_should_error_constant_override_view() {
    let path = Path::new("test_cases/should_error/constant_override_view.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(&result, CheckResult::PrepareError(PrepareSpecError::ConstantSubstitution(message)) if message.contains("cannot be a constant")),
        "got: {result:?}"
    );
}

/// A NEXT action replaced by a constant is rejected, as TLC does ("The next state
/// action Next cannot be a constant"), rather than checked with no transitions.
#[test]
fn test_should_error_constant_override_next() {
    let path = Path::new("test_cases/should_error/constant_override_next.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(&result, CheckResult::PrepareError(PrepareSpecError::ConstantSubstitution(message)) if message.contains("cannot be a constant")),
        "got: {result:?}"
    );
}

/// A module without its closing `====` line is a parse error, as in SANY, so a
/// truncated file is not checked as if it were whole (#282).
#[test]
fn test_should_error_no_closing_line() {
    let path = Path::new("test_cases/should_error/no_closing_line.tla");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let error = match parse(&input) {
        Ok(_) => panic!("a module without ==== must not parse"),
        Err(error) => error,
    };
    assert!(
        error.message.contains("the module is not closed"),
        "{}",
        error.message
    );
}

/// A `====` after other text on its line ends the module, as in SANY (#341):
/// `InvSmall == x < 1 ====` defines `InvSmall`, which is violated at `x = 1`.
#[test]
fn test_should_violate_closing_line_after_text() {
    let path = Path::new("test_cases/should_violate/closing_line_after_text.tla");
    assert!(
        matches!(check_spec_file(path), CheckResult::InvariantViolation(..)),
        "InvSmall must be checked and violated"
    );
}

/// In a module without its `====` line, an earlier syntax error is reported
/// first, as SANY reports the first error in the file (#282).
#[test]
fn test_should_error_no_closing_line_after_a_syntax_error() {
    let input = "---- MODULE M ----\nVARIABLE x\nInit == x = ) 0\nNext == x' = x\n";
    let error = match parse(input) {
        Ok(_) => panic!("a module without ==== must not parse"),
        Err(error) => error,
    };
    assert!(
        error.message.contains("unexpected `)`"),
        "{}",
        error.message
    );
}

/// In a module without its `====` line, a warning that is not a parse failure
/// (here the `/` integer-division warning) does not replace the "not closed"
/// error (#282).
#[test]
fn test_should_error_no_closing_line_with_a_warning() {
    let input = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (7 / 2) - x\n";
    let error = match parse(input) {
        Ok(_) => panic!("a module without ==== must not parse"),
        Err(error) => error,
    };
    assert!(
        error.message.contains("the module is not closed"),
        "{}",
        error.message
    );
}

/// A `====` after a separator's dashes on the same line closes the module, as
/// in SANY (#282).
#[test]
fn test_should_pass_closing_line_after_separator_dashes() {
    let input = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n---- ====\n";
    assert!(parse(input).is_ok());
}

/// An untaken disjunct's side effect does not happen: `TLCSet(1, 5)` in
/// `x = 0 \/ TLCSet(1, 5)` is never evaluated, so `TLCGet(1)` stays 0, as in
/// TLC (#286).
#[test]
fn test_should_pass_untaken_disjunct_side_effect() {
    let path = Path::new("test_cases/should_pass/untaken_disjunct_side_effect.tla");
    let result = check_spec_file(path);
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
}

/// In `Next`, TLC takes both sides of a `\/` and every witness of an `\E` even
/// once every variable is assigned, so `TLCSet(1, 5)` in `x' > 0 \/ TLCSet(1, 5)`
/// and under `\E i \in {1, 2}` runs and `TLCGet(1) = 0` is violated, and the
/// `TLCSet` after `x > -1 \/ x > -2` runs once for each disjunct, as in TLC
/// (#345). Asserted under the walker engine.
#[test]
fn test_should_violate_next_disjunct_side_effect() {
    if inference_engine_selected() {
        return;
    }
    for name in [
        "next_disjunct_side_effect",
        "next_exists_side_effect",
        "next_continuation_side_effect",
    ] {
        let path = format!("test_cases/should_violate/{name}.tla");
        let result = check_spec_file(Path::new(&path));
        assert!(
            matches!(result, CheckResult::InvariantViolation(..)),
            "{name}: got {result:?}"
        );
    }
}

/// A definition without arguments that reads no state is a value TLC computes
/// once before the search, so `TLCSet(1, 5)` in `G == TRUE \/ TLCSet(1, 5)` never
/// runs and `TLCGet(1) = 0` holds, as in TLC (#345). Walker only.
#[test]
fn test_should_pass_next_constant_definition_is_a_value() {
    if inference_engine_selected() {
        return;
    }
    let path = Path::new("test_cases/should_pass/next_constant_definition_is_a_value.tla");
    let result = check_spec_file(path);
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
}

/// In `Next`, a `\/` or `\E` reached through `\A`, `IF`, `CASE`, `LET`, `=>`,
/// an operator call or an instance operator is walked on every branch, before
/// and after the assignment, as TLC's `getNextStates` does: 2^9 successors of
/// the initial state, 513 states generated, as TLC counts (#345). Asserted under
/// the walker engine.
#[test]
fn test_should_pass_next_branches_every_disjunct() {
    if inference_engine_selected() {
        return;
    }
    let path = Path::new(
        "test_cases/should_pass/next_branches_every_disjunct/next_branches_every_disjunct.tla",
    );
    match check_spec_file(path) {
        CheckResult::Ok(stats) => {
            assert_eq!((stats.states_generated, stats.distinct_states), (513, 2))
        }
        other => panic!("got: {other:?}"),
    }
}

/// A variable assigned only at an index (`f'[1] = 1`) is not yet assigned, so
/// the disjunction that assigns its other index is still walked: 3 states.
/// Indexed primed assignment is a walker extension (TLC rejects the spec), so
/// this is asserted only under the walker engine.
#[test]
fn test_should_pass_indexed_assignment_then_disjunction() {
    if inference_engine_selected() {
        return;
    }
    let path = Path::new("test_cases/should_pass/indexed_assignment_then_disjunction.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("got: {other:?}"),
    }
}

/// `TLCSet` with an index that is not an integer is an error with TLC's
/// message.
#[test]
fn test_should_error_tlcset_string_index() {
    let path = Path::new("test_cases/should_error/tlcset_string_index.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(&result, CheckResult::InitError(error, _) if error.to_string().contains("should be a nonnegative integer")),
        "got: {result:?}"
    );
}

/// `TLCSet` with a negative index is an error with TLC's message (#286).
#[test]
fn test_should_error_tlcset_negative_index() {
    let path = Path::new("test_cases/should_error/tlcset_negative_index.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(&result, CheckResult::InitError(error, _) if error.to_string().contains("should be a nonnegative integer, but instead it is: -1")),
        "got: {result:?}"
    );
}

/// A negative `TLCSet` index after the first step that makes an action enabled
/// is not evaluated, as in TLC: `WF_y(A)`, `ENABLED <<A>>_y` and `ENABLED B`
/// stop at that step, on both engines (#286).
#[test]
fn test_should_pass_tlcset_negative_index_after_an_enabled_step() {
    for name in [
        "tlcset_negative_index_fairness",
        "tlcset_negative_index_enabled",
    ] {
        let path = format!("test_cases/should_pass/{name}.tla");
        for use_inference_engine in [false, true] {
            let config = CheckerConfig {
                use_inference_engine,
                ..Default::default()
            };
            let result = check_loaded(Path::new(&path), config);
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 3),
                "{name}.tla (inference engine: {use_inference_engine}): got {result:?}"
            );
        }
    }
}

/// The subscript of `ENABLED <<A>>_v` is evaluated where the `ENABLED` is
/// written, not inside `A`'s own `\E self` (#286): `<<pc[self]>>` names the
/// invariant's `self`.
#[test]
fn test_should_pass_enabled_subscript_bound_name() {
    let path = "test_cases/should_pass/enabled_subscript_bound_name.tla";
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        let result = check_loaded(Path::new(path), config);
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 4),
            "inference engine: {use_inference_engine}: got {result:?}"
        );
    }
}

/// An error in the branch TLC evaluates before it finds `ENABLED B` true is
/// reported on both engines, as in TLC (#286).
#[test]
fn test_should_error_enabled_error_before_enabled_step() {
    let path = "test_cases/should_error/enabled_error_before_enabled_step.tla";
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        let result = check_loaded(Path::new(path), config);
        assert!(
            format!("{result:?}").contains("The second argument of % should be a positive number"),
            "inference engine: {use_inference_engine}: got {result:?}"
        );
    }
}

/// A call into a parameterized instance keeps its sub-action labels once every
/// variable is assigned: the walker still names the transitions `I.GoA` and
/// `I.GoB` (#345). Labels are the walker's, so this is asserted only under
/// the walker engine.
#[test]
fn test_should_pass_parameterized_instance_labels() {
    if inference_engine_selected() {
        return;
    }
    let path = Path::new(
        "test_cases/should_pass/parameterized_instance_labels/parameterized_instance_labels.tla",
    );
    match check_spec_file_allow_deadlock(path) {
        CheckResult::Ok(stats) => {
            let labels = format!("{:?}", stats.transitions_by_action);
            assert!(
                labels.contains("I.GoA") && labels.contains("I.GoB"),
                "{labels}"
            );
        }
        other => panic!("got: {other:?}"),
    }
}

/// `UNCHANGED e` for an expression `e` is `e' = e`, as in TLC (#255):
/// `UNCHANGED f[i]` keeps index `i` and lets the other flip, so `f` reaches
/// `<<1, 1>>`.
#[test]
fn test_should_violate_unchanged_function_application() {
    let path = Path::new("test_cases/should_violate/unchanged_function_application.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InvariantViolation(..)),
        "got: {result:?}"
    );
}

/// `UNCHANGED f[1]'` is rejected, as TLC rejects it, rather than read as
/// `f'[1] = f'[1]` (#255).
#[test]
fn test_should_error_unchanged_primed_application() {
    let input = "---- MODULE M ----\nVARIABLE f\nInit == f = <<0, 0>>\nNext == f' = f /\\ UNCHANGED f[1]'\n====\n";
    let error = next_parse_error(input);
    assert!(
        error.contains("precedence conflict between `UNCHANGED` and `'`"),
        "SANY reports a precedence conflict between UNCHANGED and ', got: {error}"
    );
}

/// Text after a `----` separator on its line is module text, as in SANY
/// (#350): `---- Next == x' = x` defines `Next`.
#[test]
fn test_should_pass_separator_then_definition() {
    let path = Path::new("test_cases/should_pass/separator_then_definition.tla");
    let result = check_spec_file_allow_deadlock(path);
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
}

/// An indented `----` is a separator, not four minus signs (#351).
#[test]
fn test_should_pass_separator_indented() {
    let path = Path::new("test_cases/should_pass/separator_indented.tla");
    let result = check_spec_file(path);
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
}

/// A `----` after other text on its line is a separator too, as in SANY (#351).
#[test]
fn test_should_pass_separator_after_text() {
    let path = Path::new("test_cases/should_pass/separator_after_text.tla");
    let result = check_spec_file(path);
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
}

/// A `----` separator followed by `====` on the same line ends the module, as
/// in SANY: `Inv` before it is checked and violated.
#[test]
fn test_should_violate_separator_then_closing_line() {
    let path = Path::new("test_cases/should_violate/separator_then_closing_line.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InvariantViolation(..)),
        "got: {result:?}"
    );
}

/// `UNCHANGED M!vars` of an instance's definition is `M!vars' = M!vars`, as in
/// TLC (#211): 3 distinct states, no error.
#[test]
fn test_should_pass_unchanged_qualified_name() {
    let path =
        Path::new("test_cases/should_pass/unchanged_qualified_name/unchanged_qualified_name.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("got: {other:?}"),
    }
}

/// `UNCHANGED M!vars` is an equality that must hold: with `x' = 3` it is
/// FALSE, so the state `x = 2` deadlocks, as in TLC (#211).
#[test]
fn test_should_error_unchanged_qualified_name_deadlock() {
    let path = Path::new(
        "test_cases/should_error/unchanged_qualified_name_deadlock/unchanged_qualified_name_deadlock.tla",
    );
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::Deadlock(..)),
        "got: {result:?}"
    );
}

/// `UNCHANGED P(1)!vars` of a parameterized instance is `P(1)!vars' = P(1)!vars`,
/// as in TLC (#211): 3 distinct states, no error.
#[test]
fn test_should_pass_unchanged_parameterized_instance() {
    let path = Path::new(
        "test_cases/should_pass/unchanged_qualified_name/unchanged_parameterized_instance.tla",
    );
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("got: {other:?}"),
    }
}

/// `UNCHANGED Dbl(x)` of an operator call is `Dbl(x)' = Dbl(x)`, as in TLC: the
/// step from `x = 2` to `x = 0` changes it and is not taken, so 3 distinct
/// states, no error.
#[test]
fn test_should_pass_unchanged_operator_call() {
    let path = Path::new("test_cases/should_pass/unchanged_operator_call.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("got: {other:?}"),
    }
}

/// The Unicode forms `≜`, `÷`, `⟨ ⟩`, `∘`, `≺`, `⇔` and `↝` read as their ASCII
/// forms, as in SANY (#194): TLC 2026.10.03 finds 3 distinct states and no error.
#[test]
fn test_should_pass_unicode_operator_forms() {
    let path = Path::new("test_cases/should_pass/unicode_operator_forms.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("got: {other:?}"),
    }
}

/// Junction-list bullets are aligned by character, so `Init ≜ ∧ ...` with its
/// bullets under the first, nested `∨ ∧` lists, `0‥2` and `⟨Next⟩_vars` read as
/// in SANY (#194): TLC 2026.10.03 finds 6 distinct states and no error.
#[test]
fn test_should_pass_unicode_layout() {
    let path = Path::new("test_cases/should_pass/unicode_layout.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 6),
        other => panic!("got: {other:?}"),
    }
}

/// Bullets align by UTF-16 code unit, as in SANY: the emoji in the comment counts
/// two columns, so the second `/\` continues the list and `Next` has two
/// conjuncts. TLC 2026.10.03 finds 2 distinct states (#194).
#[test]
fn test_should_pass_unicode_layout_wide() {
    let path = Path::new("test_cases/should_pass/unicode_layout_wide.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        other => panic!("got: {other:?}"),
    }
}

/// `ASSUME Name == e` and `THEOREM`/`LEMMA`/`COROLLARY Name == e` define `Name`
/// as `e`, as in SANY (#214, #234). A theorem followed by a proof, and one
/// stated as `ASSUME ... PROVE`, are still read. A theorem named like an
/// invariant is not checked as one. TLC finds 2 distinct states.
#[test]
fn test_should_pass_named_assume_theorem() {
    let path = Path::new("test_cases/should_pass/named_assume_theorem.tla");
    let spec = parse(&fs::read_to_string(path).unwrap()).unwrap();
    assert!(
        !spec
            .invariant_names
            .iter()
            .flatten()
            .any(|n| n.as_ref() == "InvT"),
        "{:?}",
        spec.invariant_names
    );
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        other => panic!("got: {other:?}"),
    }
}

/// A theorem body that fails to parse inside parentheses does not leave the
/// parser treating the rest of the module as parenthesized: `Inv`'s bullets keep
/// their alignment, and `Inv` is violated as in TLC.
#[test]
fn test_should_violate_theorem_paren_failure() {
    let path = Path::new("test_cases/should_violate/theorem_paren_failure.tla");
    let spec = parse(&fs::read_to_string(path).expect("fixture exists")).expect("spec parses");
    assert!(!spec.definitions.contains_key("T"), "T must not parse");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InvariantViolation(..)),
        "got: {result:?}"
    );
}

/// The same for an ordinary definition that fails to parse inside parentheses.
#[test]
fn test_should_violate_definition_paren_failure() {
    let path = Path::new("test_cases/should_violate/definition_paren_failure.tla");
    let spec = parse(&fs::read_to_string(path).expect("fixture exists")).expect("spec parses");
    assert!(
        spec.unparsed_definition("Foo").is_some(),
        "Foo must not parse"
    );
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InvariantViolation(..)),
        "got: {result:?}"
    );
}

/// A cfg directive cannot name a named `ASSUME` or `THEOREM`, as in TLC, though
/// expressions can use those names.
#[test]
fn test_should_error_cfg_names_theorem() {
    let path = Path::new("test_cases/should_error/cfg_names_theorem.tla");
    let input = fs::read_to_string(path).unwrap();
    for directive in [
        "INVARIANT APos",
        "INVARIANT TInv",
        "PROPERTY TLive",
        "PROPERTY TSafe",
        "CONSTANT N <- TTwo",
    ] {
        let mut spec = parse(&input).expect("spec parses");
        let cfg = parse_cfg(&format!(
            "CONSTANT N = 3\nSPECIFICATION Spec\n{directive}\n"
        ))
        .expect("cfg parses");
        let Err(message) = apply_config(
            &cfg,
            &mut spec,
            &mut Env::new(),
            &mut CheckerConfig::default(),
            &[],
            &[],
            false,
        ) else {
            panic!("{directive} must be rejected");
        };
        assert!(
            message.contains("not found in spec") || message.contains("no definition 'TTwo'"),
            "{directive}: {message}"
        );
    }
}

/// A theorem name cannot be replaced from the cfg either, as in TLC.
#[test]
fn test_should_error_cfg_overrides_theorem() {
    let path = Path::new("test_cases/should_error/cfg_names_theorem.tla");
    let input = fs::read_to_string(path).unwrap();
    let spec = parse(&input).expect("spec parses");
    let cfg = parse_cfg("CONSTANT N = 3\nCONSTANT TTwo <- APos\nSPECIFICATION Spec\n")
        .expect("cfg parses");
    let Err(message) = override_operators(&cfg, spec, &input, Some(path), &[]) else {
        panic!("TTwo <- APos must be rejected");
    };
    assert!(
        message.contains("'TTwo' is neither a CONSTANT"),
        "{message}"
    );
}

/// A theorem of a module brought in by an unnamed `INSTANCE` cannot be named from
/// the cfg, as in TLC.
#[test]
fn test_should_error_cfg_names_instance_theorem() {
    let path = Path::new(
        "test_cases/should_error/cfg_names_instance_theorem/cfg_names_instance_theorem.tla",
    );
    let mut spec = parse(&fs::read_to_string(path).unwrap()).expect("spec parses");
    tla_checker::modules::merge_extended_declarations(&mut spec, path).expect("modules load");
    let cfg =
        parse_cfg(&fs::read_to_string(path.with_extension("cfg")).unwrap()).expect("cfg parses");
    let Err(message) = apply_config(
        &cfg,
        &mut spec,
        &mut Env::new(),
        &mut CheckerConfig::default(),
        &[],
        &[],
        false,
    ) else {
        panic!("INVARIANT MT must be rejected");
    };
    assert!(message.contains("'MT' not found in spec"), "{message}");
}

/// A theorem is not suggested as an unchecked invariant, since the cfg cannot
/// name it.
#[test]
fn test_should_pass_theorem_not_suggested_as_invariant() {
    let spec = parse(
        "VARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nTHEOREM Bounded == x \\in 0..2\nInv == x < 3",
    )
    .expect("spec parses");
    let warning =
        tla_checker::checker::unchecked_predicate_warning(&spec, &CheckerConfig::default());
    assert!(
        warning.as_deref().is_none_or(|w| !w.contains("Bounded")),
        "{warning:?}"
    );
}

/// A cfg `CONSTANT T = v` does not replace a theorem `T` from an extended module,
/// as in TLC: `Inv == T` holds.
#[test]
fn test_should_pass_theorem_constant_ignored() {
    let path =
        Path::new("test_cases/should_pass/theorem_constant_ignored/theorem_constant_ignored.tla");
    let result = check_spec_file(path);
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
}

/// A theorem of an inline submodule does not hide the enclosing module's constant
/// of the same name, which takes its cfg value: SANY and TLC accept the spec.
#[test]
fn test_should_pass_theorem_in_submodule() {
    let path = Path::new("test_cases/should_pass/theorem_in_submodule.tla");
    let result = check_spec_file(path);
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
}

/// A theorem of an inline submodule does not hide an ordinary definition of the
/// same name in the enclosing module: the cfg value `Bound = 1` overrides the
/// outer `Bound`, and `Inv` is violated, as in TLC.
#[test]
fn test_should_violate_theorem_redefined_after_submodule() {
    let path = Path::new("test_cases/should_violate/theorem_redefined_after_submodule.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InvariantViolation(..)),
        "got: {result:?}"
    );
}

/// The cfg can name the enclosing module's `Inv` even though an inline submodule
/// has a theorem `Inv`: `Inv` is checked and violated, as in TLC.
#[test]
fn test_should_violate_theorem_redefined_invariant() {
    let path = Path::new("test_cases/should_violate/theorem_redefined_invariant.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InvariantViolation(..)),
        "got: {result:?}"
    );
}

/// A theorem of an inline submodule does not hide a name declared outside it: a
/// definition of the root over a theorem name of a module it extends or instances
/// is the one the cfg names, and a recursive operator or a named instance declared
/// after a submodule theorem of the same name replaces it. TLC reports each
/// invariant violated.
#[test]
fn test_should_violate_theorem_name_reused() {
    for name in [
        "theorem_extended",
        "theorem_extended_substituted",
        "theorem_instanced",
        "theorem_redefined_recursive",
        "theorem_redefined_instance",
    ] {
        let path = format!("test_cases/should_violate/theorem_name_reused/{name}.tla");
        let result = check_spec_file(Path::new(&path));
        assert!(
            matches!(result, CheckResult::InvariantViolation(..)),
            "{name}: {result:?}"
        );
    }
}

fn reachable_states(path: &Path) -> usize {
    match check_spec_file(path) {
        CheckResult::Ok(stats) => stats.states_explored,
        other => panic!("{}: {other:?}", path.display()),
    }
}

/// A call `T(e)` of an operator parameter inside a recursive operator is
/// analyzed with the operator passed in, so a constant quantifier domain around a
/// temporal formula is accepted, as in TLC (#391): 3 distinct states.
#[test]
fn test_should_pass_operator_parameter_call_recursive() {
    let path = Path::new(
        "test_cases/should_pass/operator_parameter_call/operator_parameter_call_recursive.tla",
    );
    assert_eq!(reachable_states(path), 3);
}

/// The same through an operator of an extended module, which the parser does not
/// inline (#391).
#[test]
fn test_should_pass_operator_parameter_call_extended() {
    let path = Path::new(
        "test_cases/should_pass/operator_parameter_call/operator_parameter_call_extended.tla",
    );
    assert_eq!(reachable_states(path), 3);
}

/// A doubly recursive operator calling its operator parameter is not inlined
/// into the SPECIFICATION level after level: it is not temporal once its
/// arguments are in place (#391). TLC finds 3 distinct states.
#[test]
fn test_should_pass_operator_parameter_call_doubly_recursive() {
    let path = Path::new(
        "test_cases/should_pass/operator_parameter_call/operator_parameter_call_doubly_recursive.tla",
    );
    assert_eq!(reachable_states(path), 3);
}

/// A primed operator reached through two levels of higher-order calls
/// (`Apply(Twice, 5)` with `Twice(v) == Apply(Chk, v)`) is seen as primed when
/// `Apply` is entered a second time with another operator, so it is not evaluated
/// as a guard: 3 distinct states, as TLC. Guards the re-entry rule of the
/// analysis walker; main already gets this right.
#[test]
fn test_should_pass_nested_operator_argument_prime() {
    let path = Path::new(
        "test_cases/should_pass/operator_parameter_call/nested_operator_argument_prime.tla",
    );
    assert_eq!(reachable_states(path), 3);
}

/// A temporal operator reached through nested higher-order calls is inlined into
/// the property, which is violated, as TLC reports, under both liveness engines.
#[test]
fn test_should_violate_nested_operator_argument_temporal() {
    let path = Path::new(
        "test_cases/should_violate/operator_parameter_call/nested_operator_argument_temporal.tla",
    );
    for engine in [
        tla_checker::checker::LivenessEngine::Tableau,
        tla_checker::checker::LivenessEngine::Legacy,
    ] {
        let config = CheckerConfig {
            liveness_engine: engine,
            ..Default::default()
        };
        let result = check_spec_file_with_config(path, config);
        assert!(
            matches!(result, CheckResult::LivenessViolation(..)),
            "{engine:?}: {result:?}"
        );
    }
}

/// A state guard reached through nested higher-order calls is seen as reading
/// the state: the tableau engine reports the property violated, as TLC does, and
/// the legacy engine refuses the guarded form instead of passing it.
#[test]
fn test_should_violate_nested_operator_argument_state() {
    let path = Path::new(
        "test_cases/should_violate/operator_parameter_call/nested_operator_argument_state.tla",
    );
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::LivenessViolation(..)),
        "got: {result:?}"
    );
    let input = fs::read_to_string(path).unwrap();
    let mut spec = parse(&input).expect("spec parses");
    tla_checker::modules::merge_extended_declarations(&mut spec, path).expect("modules load");
    let cfg =
        parse_cfg(&fs::read_to_string(path.with_extension("cfg")).unwrap()).expect("cfg parses");
    let mut config = CheckerConfig {
        liveness_engine: tla_checker::checker::LivenessEngine::Legacy,
        spec_path: Some(path.to_path_buf()),
        ..Default::default()
    };
    let Err(message) = apply_config(
        &cfg,
        &mut spec,
        &mut Env::new(),
        &mut config,
        &[],
        &[],
        false,
    ) else {
        panic!("the legacy engine must refuse the state-guarded property");
    };
    assert!(
        message.contains("guarded by a condition on the state"),
        "{message}"
    );
}

/// An operator argument that grows at every recursion level
/// (`Grow(LAMBDA y : Pos(T, y), s, k - 1)`) does not make the analysis recurse
/// without end: 3 distinct states, as TLC.
#[test]
fn test_should_pass_growing_operator_argument() {
    let path =
        Path::new("test_cases/should_pass/operator_parameter_call/growing_operator_argument.tla");
    assert_eq!(reachable_states(path), 3);
}

/// A recursive operator passing itself nine different operators is analyzed in
/// linear, not factorial, time: 3 distinct states, as TLC.
#[test]
fn test_should_pass_many_operator_arguments() {
    if inference_engine_selected() {
        return;
    }
    let path =
        Path::new("test_cases/should_pass/operator_parameter_call/many_operator_arguments.tla");
    let started = std::time::Instant::now();
    assert_eq!(reachable_states(path), 3);
    assert!(started.elapsed().as_secs() < 5, "{:?}", started.elapsed());
}

/// The same under a SPECIFICATION: the recursive operator is not inlined into the
/// spec level after level (main does not finish), 3 distinct states, as TLC.
#[test]
fn test_should_pass_many_operator_arguments_spec() {
    let path = Path::new(
        "test_cases/should_pass/operator_parameter_call/many_operator_arguments_spec.tla",
    );
    let started = std::time::Instant::now();
    assert_eq!(reachable_states(path), 3);
    assert!(started.elapsed().as_secs() < 5, "{:?}", started.elapsed());
}

/// A recursive operator that calls itself with a different operator argument
/// (`Up(Neg, 1)` recursing as `Up(Pos, k - 1)`) is not taken to read the state:
/// its set is a constant quantifier domain, as in TLC (3 distinct states).
#[test]
fn test_should_pass_recursive_operator_switching_argument() {
    let path = Path::new(
        "test_cases/should_pass/operator_parameter_call/recursive_operator_switching_argument.tla",
    );
    assert_eq!(reachable_states(path), 3);
}

/// A recursive operator whose own body is temporal (`Prop(k) == IF k = 0 THEN
/// []<>(x = 5) ELSE Prop(k - 1)`) is still inlined into the property, which both
/// liveness engines report violated: `x` never reaches 5.
#[test]
fn test_should_violate_recursive_temporal_property() {
    let path = Path::new(
        "test_cases/should_violate/operator_parameter_call/recursive_temporal_property.tla",
    );
    for liveness_engine in [
        tla_checker::checker::LivenessEngine::Legacy,
        tla_checker::checker::LivenessEngine::Tableau,
    ] {
        let config = CheckerConfig {
            liveness_engine,
            ..Default::default()
        };
        let result = check_spec_file_with_config(path, config);
        assert!(
            matches!(result, CheckResult::LivenessViolation(..)),
            "{liveness_engine:?}: {result:?}"
        );
    }
}

/// A recursive operator that switches to an operator reading the state
/// (`R(ConstOp, 1)` recursing as `R(StateOp, k - 1)`) makes the function built
/// from it depend on the state, so `f'` is evaluated in the next state: no
/// violation, 3 distinct states, as TLC.
#[test]
fn test_should_pass_recursive_operator_switching_to_state() {
    let path = Path::new(
        "test_cases/should_pass/operator_parameter_call/recursive_operator_switching_to_state.tla",
    );
    assert_eq!(reachable_states(path), 3);
}

/// A quantifier domain built by a recursive operator that switches to an operator
/// reading the state is state-dependent, and is refused as on main.
#[test]
fn test_should_violate_recursive_operator_switching_to_state_domain() {
    let path = Path::new(
        "test_cases/should_violate/operator_parameter_call/recursive_operator_switching_to_state_domain.tla",
    );
    let input = fs::read_to_string(path).unwrap();
    let mut spec = parse(&input).expect("spec parses");
    let cfg =
        parse_cfg(&fs::read_to_string(path.with_extension("cfg")).unwrap()).expect("cfg parses");
    let mut config = CheckerConfig {
        spec_path: Some(path.to_path_buf()),
        ..Default::default()
    };
    let Err(message) = apply_config(
        &cfg,
        &mut spec,
        &mut Env::new(),
        &mut config,
        &[],
        &[],
        false,
    ) else {
        panic!("a state-dependent quantifier domain must be refused");
    };
    assert!(
        message.contains("does not depend on the state"),
        "{message}"
    );
}

/// A chain of 22 recursive higher-order operators, each passing its operator to the
/// next and calling itself with another, is analyzed in linear time: 3 distinct
/// states, as TLC.
#[test]
fn test_should_pass_recursive_operator_chain() {
    if inference_engine_selected() {
        return;
    }
    let path =
        Path::new("test_cases/should_pass/operator_parameter_call/recursive_operator_chain.tla");
    let started = std::time::Instant::now();
    assert_eq!(reachable_states(path), 3);
    assert!(started.elapsed().as_secs() < 5, "{:?}", started.elapsed());
}

/// Two different `LET` operators named `H`, each passed to the same higher-order
/// operator, are analyzed separately: `f`, which reads the state through the inner
/// `H`, is not taken as a constant function, so `f'[0]` is evaluated in the next
/// state. TLC reports the first invariant violated and passes the second.
#[test]
fn test_let_operators_named_alike() {
    let violating = Path::new(
        "test_cases/should_violate/operator_parameter_call/let_operators_named_alike.tla",
    );
    let result = check_spec_file(violating);
    assert!(
        matches!(result, CheckResult::InvariantViolation(..)),
        "got: {result:?}"
    );
    let passing =
        Path::new("test_cases/should_pass/operator_parameter_call/let_operators_named_alike.tla");
    assert_eq!(reachable_states(passing), 3);
}

/// A chain of 20 operators, each passing the previous one to a higher-order
/// operator in two branches, is analyzed in linear time, as a module definition or
/// as a `LET` operator: 3 distinct states, as TLC.
#[test]
fn test_should_pass_operator_argument_fan_out() {
    for name in ["operator_argument_fan_out", "let_operator_argument_fan_out"] {
        let path = format!("test_cases/should_pass/operator_parameter_call/{name}.tla");
        let started = std::time::Instant::now();
        assert_eq!(reachable_states(Path::new(&path)), 3, "{name}");
        assert!(
            started.elapsed().as_secs() < 2,
            "{name}: {:?}",
            started.elapsed()
        );
    }
}

/// `SelectSeq(s, Test)` takes its test as an operator name, an operator
/// parameter, an instance operator `M!Odd`, a `LET` operator or a `LAMBDA`, as in
/// TLC (#212): every invariant holds.
#[test]
fn test_should_pass_selectseq_named_test() {
    let path = Path::new("test_cases/should_pass/selectseq_named_test/selectseq_named_test.tla");
    let result = check_spec_file(path);
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
}

/// `SortSeq(s, Op)` takes its comparator as an operator name or an operator
/// parameter as well as a `LAMBDA`, as in TLC.
#[test]
fn test_should_pass_sortseq_named_comparator() {
    let path = Path::new("test_cases/should_pass/sortseq_named_comparator.tla");
    let result = check_spec_file(path);
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
}

/// An error in a `SortSeq` comparator is reported, as in TLC, rather than
/// treated as "equal" and dropped.
#[test]
fn test_should_error_sortseq_comparator_error() {
    let path = Path::new("test_cases/should_error/sortseq_comparator_error.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InvariantError(..)),
        "got: {result:?}"
    );
}

/// A `SortSeq` comparator that fails only on a later pair is reported, as in TLC,
/// instead of aborting the sort with a panic.
#[test]
fn test_should_error_sortseq_comparator_error_later() {
    let path = Path::new("test_cases/should_error/sortseq_comparator_error_later.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InvariantError(..)),
        "got: {result:?}"
    );
}

/// A `SortSeq` comparator that is not an order still gives a sequence, as in TLC,
/// instead of a panic.
#[test]
fn test_should_pass_sortseq_not_an_order() {
    let path = Path::new("test_cases/should_pass/sortseq_not_an_order.tla");
    let result = check_spec_file(path);
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
}

/// A named `SelectSeq` test that reads a primed variable is seen by both engines:
/// TLC finds 4 distinct states.
#[test]
fn test_should_pass_selectseq_primed_test() {
    let path = Path::new("test_cases/should_pass/selectseq_primed_test.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4),
        other => panic!("got: {other:?}"),
    }
}

/// `SortSeq` with a partial order sorts as TLC's insertion sort does: each element
/// moves left past every earlier one it precedes.
#[test]
fn test_should_pass_sortseq_partial_order() {
    let path = Path::new("test_cases/should_pass/sortseq_partial_order.tla");
    let result = check_spec_file(path);
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
}

/// A quantifier bound name that matches a parameterized definition (`n` and
/// `n(k) == x + k`) is not followed into that definition, so the domain `S(2)` is
/// still constant and `Live` holds, as in TLC.
#[test]
fn test_should_pass_bound_name_like_definition() {
    let path = Path::new("test_cases/should_pass/bound_name_like_definition.tla");
    let result = check_spec_file(path);
    assert!(matches!(result, CheckResult::Ok(_)), "got: {result:?}");
}

/// An operator parameter passed to `SelectSeq` or `SortSeq` reads no state and is
/// not temporal: a quantifier domain built from one is constant, and a recursive
/// operator using one is not inlined into the specification. TLC passes each spec.
#[test]
fn test_should_pass_seq_operator_parameter() {
    for name in [
        "selectseq_parameter_in_domain",
        "selectseq_named_parameter_in_domain",
        "selectseq_extended_parameter_in_domain",
        "sortseq_parameter_in_domain",
        "selectseq_parameter_in_specification",
        "sortseq_parameter_in_specification",
    ] {
        let path = format!("test_cases/should_pass/seq_operator_parameter/{name}.tla");
        let (sender, receiver) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let result = check_spec_file(Path::new(&path));
            let passed = matches!(result, CheckResult::Ok(_));
            sender.send((passed, format!("{result:?}"))).ok();
        });
        match receiver.recv_timeout(std::time::Duration::from_secs(60)) {
            Ok((passed, result)) => assert!(passed, "{name}: {result}"),
            Err(_) => panic!("{name}: no result within 60s"),
        }
    }
}

/// A `SortSeq` comparator with the wrong arity is rejected even when the sequence
/// is too short for the comparator to be called; SANY rejects it.
#[test]
fn test_should_error_sortseq_comparator_arity() {
    let path = Path::new("test_cases/should_error/sortseq_comparator_arity.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InvariantError(..)),
        "got: {result:?}"
    );
}

/// A `SelectSeq` test with the wrong arity is rejected even on an empty sequence,
/// where it is never applied; SANY rejects it.
#[test]
fn test_should_error_selectseq_test_arity() {
    let path = Path::new("test_cases/should_error/selectseq_test_arity.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InvariantError(..)),
        "got: {result:?}"
    );
}

/// The `SortSeq` comparator's arity is checked before the sequence is evaluated,
/// so the arity error is reported first, as SANY reports it.
#[test]
fn test_should_error_sortseq_arity_before_sequence() {
    let path = Path::new("test_cases/should_error/sortseq_arity_before_sequence.tla");
    match check_spec_file(path) {
        CheckResult::InvariantError(error, ..) => {
            let message = error.to_string();
            assert!(message.contains("exactly 2 arguments"), "{message}");
        }
        other => panic!("got: {other:?}"),
    }
}

/// A primed test passed through a recursive higher-order operator to `SelectSeq`
/// stays primed for both engines, so the step to `x = 2` is taken and `Inv` is
/// violated, as in TLC.
#[test]
fn test_should_violate_selectseq_primed_test_recursive() {
    let path = Path::new("test_cases/should_violate/selectseq_primed_test_recursive.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::InvariantViolation(..)),
        "got: {result:?}"
    );
}

/// `Permutations(S)` is the set of functions from `S` onto `S`, as in TLC: a
/// permutation of model values applies to them (`p[p[a]] = a`), and one of
/// `{1, 2}` is a sequence. 1 distinct state, as TLC.
#[test]
fn test_should_pass_permutations_functions() {
    let path =
        Path::new("test_cases/should_pass/permutations_functions/permutations_functions.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
        other => panic!("permutations_functions.tla should pass, got: {other:?}"),
    }
}

/// A cfg `SYMMETRY` TLC rejects is an error, as in TLC: explicit sequences or
/// numbers ("The symmetry values must be function records"), a definition reading
/// a variable (also through the condition of an `IF`), an empty definition, a set
/// built from a function set or a `SUBSET`, which TLC does not enumerate ("The
/// symmetry operator must specify a set of functions": a filter of one, a `UNION`
/// of one or holding one, a `CHOOSE` among them, a tuple's, record's or built
/// function's element, the `DOMAIN` of a function on one, a constant the cfg
/// replaces by one, an instance operator given one as argument, a name bound to
/// one where a later definition has the same name), and a `LET`, on which TLC
/// fails.
#[test]
fn test_should_error_invalid_symmetry() {
    for (name, reason) in [
        ("symmetry_sequences", "must be permutations"),
        ("symmetry_numbers", "must be permutations"),
        ("symmetry_variable", "reads a state variable"),
        ("symmetry_variable_set", "reads a state variable"),
        ("symmetry_empty", "holds no permutation"),
        ("symmetry_if_variable", "evaluating it failed"),
        (
            "symmetry_function_set_filter",
            "which TLC does not enumerate",
        ),
        (
            "symmetry_union_of_subset_filter",
            "which TLC does not enumerate",
        ),
        ("symmetry_union_subset", "which TLC does not enumerate"),
        (
            "symmetry_union_with_function_set",
            "which TLC does not enumerate",
        ),
        (
            "symmetry_choose_function_set",
            "which TLC does not enumerate",
        ),
        (
            "symmetry_tuple_function_set",
            "which TLC does not enumerate",
        ),
        (
            "symmetry_domain_function_set",
            "which TLC does not enumerate",
        ),
        (
            "symmetry_record_function_set",
            "which TLC does not enumerate",
        ),
        (
            "symmetry_applied_function_set",
            "which TLC does not enumerate",
        ),
        (
            "symmetry_substituted_constant",
            "which TLC does not enumerate",
        ),
        ("symmetry_instance_argument", "which TLC does not enumerate"),
        ("symmetry_bound_shadow", "which TLC does not enumerate"),
        (
            "symmetry_function_bound_shadow",
            "which TLC does not enumerate",
        ),
        ("symmetry_let", "but it is a LET"),
    ] {
        let path = format!("test_cases/should_error/symmetry_invalid/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::PrepareError(PrepareSpecError::InvalidSymmetry(symmetry, message)) => {
                assert_eq!(symmetry.as_ref(), "Sym", "{name}");
                assert!(message.contains(reason), "{name}: {message}");
            }
            other => panic!("{name}.tla should be refused, got: {other:?}"),
        }
    }
}

/// Under `--continue`, the violations recorded before the search ends with a
/// deadlock or a limit are reported with it: `InvSafe` fails at `x = 2` and at
/// `x = 3`, checked when generated, before the deadlock at `x = 3` and before the
/// state limit stops the search ahead of exploring `x = 3`.
#[test]
fn test_continue_keeps_violations_at_deadlock_and_limit() {
    let path = Path::new("test_cases/should_violate/continue_deadlock/continue_deadlock.tla");
    let expected_by_limit = [(false, None, 2usize), (true, Some(3), 2)];
    for (allow_deadlock, max_states, violations) in expected_by_limit {
        let config = CheckerConfig {
            continue_on_violation: true,
            allow_deadlock,
            max_states,
            ..Default::default()
        };
        let stats = match check_spec_file_with_config(path, config) {
            CheckResult::Deadlock(_, _, stats) if !allow_deadlock => stats,
            CheckResult::MaxStatesExceeded { stats, .. } if allow_deadlock => stats,
            other => panic!("unexpected result: {other:?}"),
        };
        assert_eq!(stats.violation_count, violations);
        assert_eq!(
            stats.violations_by_invariant,
            vec![(Some(Arc::from("InvSafe")), violations)]
        );
    }
}

/// Under `--continue`, an invariant violation recorded before a liveness property
/// fails is reported with the liveness violation.
#[test]
fn test_continue_keeps_violations_at_liveness_violation() {
    let path = Path::new("test_cases/should_violate/continue_deadlock/continue_liveness.tla");
    let config = CheckerConfig {
        continue_on_violation: true,
        ..Default::default()
    };
    let result = check_spec_file_with_config(path, config);
    assert!(
        matches!(result, CheckResult::LivenessViolation(..)),
        "got: {result:?}"
    );
    assert!(
        continue_json(path, &result).contains(
            r#""violation_count": 1, "violations_by_invariant": [{"name": "InvSafe", "count": 1}]"#
        ),
        "{}",
        continue_json(path, &result)
    );
}

/// The `--json` result of a search stopped by `--max-depth` lists the violations
/// recorded before it: `x = 2` and `x = 3`, checked when generated, before the
/// search reaches depth 4.
#[test]
fn test_continue_keeps_violations_in_json_at_depth_limit() {
    let path = Path::new("test_cases/should_violate/continue_deadlock/continue_deadlock.tla");
    let config = CheckerConfig {
        continue_on_violation: true,
        max_depth: Some(3),
        ..Default::default()
    };
    let result = check_spec_file_with_config(path, config);
    assert!(
        matches!(result, CheckResult::MaxDepthExceeded { .. }),
        "got: {result:?}"
    );
    assert!(
        continue_json(path, &result).contains(
            r#""violation_count": 2, "violations_by_invariant": [{"name": "InvSafe", "count": 2}]"#
        ),
        "{}",
        continue_json(path, &result)
    );
}

fn continue_json(path: &Path, result: &CheckResult) -> String {
    let spec = parse(&fs::read_to_string(path).unwrap()).expect("spec parses");
    tla_checker::checker::check_result_to_json(result, &spec)
}

/// An error evaluating a cfg `CONSTRAINT`, the `--check-refinement` check, a cfg
/// `VIEW` or an action `PROPERTY` on a successor names that check and ends the
/// trace at the successor (`x = 4`, where `g[4]` is out of the domain). TLC's
/// trace also ends there, except for `VIEW`, where it stops one state earlier.
/// When the `CONSTRAINT` and an action `PROPERTY` both fail, the `CONSTRAINT` is
/// named, as TLC evaluates it first.
#[test]
fn test_successor_error_names_the_check() {
    for (name, expected, refinement) in [
        (
            "successor_error_constraint",
            tla_checker::checker::SuccessorCheck::Constraint,
            None,
        ),
        (
            "successor_error_view",
            tla_checker::checker::SuccessorCheck::View,
            None,
        ),
        (
            "successor_error_refinement",
            tla_checker::checker::SuccessorCheck::Refinement,
            Some(Arc::from("A")),
        ),
        (
            "successor_error_action_property",
            tla_checker::checker::SuccessorCheck::ActionProperty,
            None,
        ),
        (
            "successor_error_constraint_and_property",
            tla_checker::checker::SuccessorCheck::Constraint,
            None,
        ),
    ] {
        let path = format!("test_cases/should_error/successor_error/{name}.tla");
        let config = CheckerConfig {
            check_refinement: refinement,
            ..Default::default()
        };
        match check_spec_file_with_config(Path::new(&path), config) {
            CheckResult::SuccessorError(check, _, trace, ..) => {
                assert_eq!(check, expected, "{name}");
                assert_eq!(
                    trace.last().map(|state| state.values[0].clone()),
                    Some(Value::Int(4)),
                    "{name}"
                );
            }
            other => panic!("{name}: unexpected result {other:?}"),
        }
    }
}

/// A `SYMMETRY` that is a constant set of functions but no `Permutations` is
/// accepted, with a warning and no reduction: 2 distinct states, as TLC.
#[test]
fn test_should_pass_symmetry_function_set() {
    let path = Path::new("test_cases/should_pass/symmetry_function_set/symmetry_function_set.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        other => panic!("symmetry_function_set.tla should pass, got: {other:?}"),
    }
}

/// SYMMETRY parts TLC accepts stay accepted, with TLC's state counts: a function
/// stored as a sequence (`Permutations` of an empty constant, 2 states; a function
/// on `{1, 2}`, 3 states) and a union of empty sets (2 states). A variable that is
/// not certainly read (an operator parameter named like it, a parameterized
/// instance's operator, an untaken branch) does not refuse the definition; each
/// of those unions holds only the 2 permutations of `{a, b}`, no more than the 2
/// arguments of the union, so TLC applies no reduction and neither does tla-rs:
/// 2 states (#411). A variable passed to an operator that ignores it is not read:
/// the definition is applied, 1 state, as TLC.
#[test]
fn test_should_pass_symmetry_functions_stored_as_sequences() {
    for (name, states) in [
        ("symmetry_emptyperm", 2),
        ("symmetry_one3", 3),
        ("symmetry_parameter_named_variable", 2),
        ("symmetry_parameterized_instance", 2),
        ("symmetry_untaken_branch", 2),
        ("symmetry_unused_argument", 1),
        ("symmetry_empty_union", 2),
    ] {
        let path = format!("test_cases/should_pass/symmetry_function_set/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, states, "{name}"),
            other => panic!("{name}.tla should pass, got: {other:?}"),
        }
    }
}

/// A cfg `SYMMETRY` is the value of its definition, as in TLC, which evaluates
/// it: `Permutations` reached through an `IF`, an operator call, a union through
/// a call, an `IF` or `CASE` on a constant is applied, with TLC's distinct-state
/// counts. As in TLC, a definition whose operator, as written, has at least as
/// many arguments as its value has permutations is not applied (a small `IF`, a
/// set of functions written out, the same `Permutations` twice, a call with an
/// unused second argument, a function application, a set difference: #411), nor
/// is an `IF` whose constant condition yields no permutation. A definition that
/// only names another applies it to no argument, so it is applied, in parentheses
/// too, and so is a filter of `Permutations`. A cfg `Sym <- Other` counts the
/// arguments of `Other` as written. Values TLC enumerates are applied: the
/// `DOMAIN` of a function on `Permutations`, a `UNION` of singletons, a user
/// infix operator's value, a `CHOOSE` of a subset of `Permutations`. A `CHOOSE`
/// between a function set and `{}`, whose form depends on TLC's order, is not
/// applied, with a warning: 2 states, as TLC, which picks `{}`.
#[test]
fn test_should_pass_symmetry_through_operators() {
    for (name, states) in [
        ("symmetry_if", 1),
        ("symmetry_call", 1),
        ("symmetry_union_call", 12),
        ("symmetry_if_constant_on", 10),
        ("symmetry_if_constant_off", 27),
        ("symmetry_case", 1),
        ("symmetry_if_extra_swap", 1),
        ("symmetry_if_small", 3),
        ("symmetry_explicit_functions", 3),
        ("symmetry_duplicate_union", 3),
        ("symmetry_call_extra_argument", 3),
        ("symmetry_parenthesized_call", 3),
        ("symmetry_function_application", 3),
        ("symmetry_set_difference", 3),
        ("symmetry_definition_union", 2),
        ("symmetry_definition_enumeration", 2),
        ("symmetry_parenthesized_definition", 2),
        ("symmetry_filter_of_permutations", 1),
        ("symmetry_override_reverse", 1),
        ("symmetry_domain_of_permutations", 1),
        ("symmetry_union_of_singletons", 1),
        ("symmetry_infix_operator", 1),
        ("symmetry_choose_subset", 1),
        ("symmetry_choose_mixed", 2),
    ] {
        let path = format!("test_cases/should_pass/symmetry_through_operators/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, states, "{name}"),
            other => panic!("{name}.tla should pass, got: {other:?}"),
        }
    }
}

/// A `SYMMETRY` whose value is a built function applied to an argument, where
/// the argument and the members of the function's domain differ in form (one a
/// function set TLC does not enumerate, the other `Permutations` or a set
/// written out), is not applied: TLC binds the function's name to the argument
/// when the function is written inline and to a member of its domain when it is
/// a definition, which the parser inlines, so tla-rs cannot tell which. TLC
/// refuses all four ("The symmetry operator must specify a set of functions");
/// not applying them explores every state, which hides none.
#[test]
fn test_symmetry_applied_function_not_applied() {
    for name in [
        "symmetry_applied_function_argument",
        "symmetry_function_argument_function_set",
        "symmetry_definition_function_domain",
        "symmetry_nested_definition_function_domain",
    ] {
        let path = format!("test_cases/should_pass/symmetry_not_applied/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2, "{name}"),
            other => panic!("{name}.tla should pass, got: {other:?}"),
        }
    }
}

/// A `SYMMETRY` reaching an instance operator defined by itself (`Op == A!Op` in
/// the module `A` instances) has no value: it is not applied, and the check runs
/// on every state.
#[test]
fn test_symmetry_instance_cycle_not_applied() {
    let path =
        Path::new("test_cases/should_pass/symmetry_instance_cycle/symmetry_instance_cycle.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        other => panic!("symmetry_instance_cycle.tla should pass, got: {other:?}"),
    }
}

/// A `SYMMETRY` whose operator, as written, has at least as many arguments as
/// its value has permutations is not applied, as in TLC, so the state it would
/// merge with the initial one is explored and violates the invariant: a call
/// with an unused argument, one defined in a module the spec extends, and a
/// definition the cfg replaces (`Sym <- Other`) by such a call, also when `Other`
/// is defined in a module the spec extends.
#[test]
fn test_should_violate_symmetry_operator_arguments() {
    for path in [
        "test_cases/should_violate/symmetry_call_extra_argument/symmetry_call_extra_argument_invariant.tla",
        "test_cases/should_violate/symmetry_extends/symmetry_extends_invariant.tla",
        "test_cases/should_violate/symmetry_override/symmetry_override_invariant.tla",
        "test_cases/should_violate/symmetry_override_extends/symmetry_override_extends_invariant.tla",
    ] {
        match check_spec_file(Path::new(path)) {
            CheckResult::InvariantViolation(..) => {}
            other => panic!("{path} should violate Inv, got: {other:?}"),
        }
    }
}

/// A cfg value for the `SYMMETRY` definition (`Sym = {a, b}`) is refused, as TLC
/// refuses it ("The symmetry function Sym must specify a set of permutations").
#[test]
fn test_should_error_symmetry_value_override() {
    let path = Path::new("test_cases/should_error/symmetry_invalid/symmetry_value_override.tla");
    let input = fs::read_to_string(path).expect("failed to read spec file");
    let spec = parse(&input).expect("spec parses");
    let cfg_input =
        fs::read_to_string(path.with_extension("cfg")).expect("failed to read cfg file");
    let tlc_cfg = parse_cfg(&cfg_input).expect("failed to parse cfg");
    let mut spec =
        override_operators(&tlc_cfg, spec, &input, Some(path), &[]).expect("overrides apply");
    let mut config = CheckerConfig::default();
    let result = apply_config(
        &tlc_cfg,
        &mut spec,
        &mut Env::new(),
        &mut config,
        &[],
        &[],
        false,
    );
    assert!(
        matches!(&result, Err(message) if message.contains("is given a value in the cfg")),
        "{result:?}"
    );
}

/// Liveness under a `SYMMETRY` reached through an `IF` and an operator call runs
/// on the graph expanded by its group, under both engines: the property that
/// holds passes, and `<>(x = p1)`, which TLC without `SYMMETRY` reports violated
/// (TLC with it misses the cycle), is violated.
#[test]
fn test_liveness_symmetry_through_operators() {
    for engine in [
        tla_checker::checker::LivenessEngine::Tableau,
        tla_checker::checker::LivenessEngine::Legacy,
    ] {
        let config = || CheckerConfig {
            liveness_engine: engine,
            ..Default::default()
        };
        let passing = Path::new(
            "test_cases/should_pass/symmetry_through_operators/symmetry_liveness_call.tla",
        );
        match check_spec_file_with_config(passing, config()) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4, "{engine:?}"),
            other => panic!("{engine:?}: symmetry_liveness_call.tla should pass, got: {other:?}"),
        }
        let violating = Path::new(
            "test_cases/should_violate/symmetry_liveness_reach/symmetry_liveness_reach.tla",
        );
        let result = check_spec_file_with_config(violating, config());
        assert!(
            matches!(result, CheckResult::LivenessViolation(..)),
            "{engine:?}: {result:?}"
        );
    }
}

/// `--check-refinement` checks `A!Init` on an initial state outside the cfg
/// `CONSTRAINT` too: `x = 5` violates it, as TLC reports.
#[test]
fn test_refinement_init_checked_outside_constraint() {
    let path = Path::new(
        "test_cases/should_violate/refinement_init_outside_constraint/refinement_init_outside_constraint.tla",
    );
    let config = CheckerConfig {
        check_refinement: Some(Arc::from("A")),
        ..Default::default()
    };
    match check_spec_file_with_config(path, config) {
        CheckResult::RefinementViolation(violation, _) => {
            assert!(violation.at_init);
            assert_eq!(violation.trace[0].values[0], Value::Int(5));
        }
        other => panic!("unexpected result: {other:?}"),
    }
}

/// A line-leading `\/` that continues an infix `\/` begun on the previous line,
/// outside any junction list, is the same infix disjunction, as in SANY: in an
/// `IF` condition, an operator body and after parenthesised operands.
#[test]
fn test_should_pass_infix_disjunction_continued() {
    let path = Path::new(
        "test_cases/should_pass/infix_disjunction_continued/infix_disjunction_continued.tla",
    );
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
        other => panic!("infix_disjunction_continued.tla should pass, got: {other:?}"),
    }
}

/// Parentheses around the operand of `UNCHANGED` and around `[Next]_v` under `[]`
/// in a `SPECIFICATION` change nothing, as in SANY (TLC: 3 distinct states, holds).
#[test]
fn test_should_pass_parenthesized_forms() {
    let path = Path::new("test_cases/should_pass/parenthesized_forms/parenthesized_forms.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("parenthesized_forms.tla should pass, got: {other:?}"),
    }
}

/// A label is accepted wherever an expression may start (#422, #420): after `(`,
/// in `CASE` arms, `LET` and `IF` parts, arguments, set, tuple and record
/// elements, and with the parameters a bound variable requires (TLC: 3 distinct
/// states, holds).
#[test]
fn test_should_pass_labels_in_expressions() {
    let path = Path::new("test_cases/should_pass/labels_in_expressions/labels_in_expressions.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("labels_in_expressions.tla should pass, got: {other:?}"),
    }
}

/// A label on the right operand of an infix `/\` (#312): the step is taken, so
/// `x` reaches 2 and `Inv` is violated, as TLC reports.
#[test]
fn test_should_violate_label_on_infix_operand() {
    let path =
        Path::new("test_cases/should_violate/label_on_infix_operand/label_on_infix_operand.tla");
    assert!(
        matches!(check_spec_file(path), CheckResult::InvariantViolation(..)),
        "the labeled conjunct is part of Next"
    );
}

/// A label with parameters, which SANY requires under a bound variable (#308):
/// the labeled disjunct sets `x` to 3 and `Inv` is violated, as TLC reports.
#[test]
fn test_should_violate_label_with_parameters() {
    let path =
        Path::new("test_cases/should_violate/label_with_parameters/label_with_parameters.tla");
    assert!(
        matches!(check_spec_file(path), CheckResult::InvariantViolation(..)),
        "the labeled disjunct is part of Next"
    );
}

/// A label on a temporal formula is read through, as in TLC: on a fairness conjunct
/// of the `SPECIFICATION` and on liveness and safety properties. `Reaches` holds only
/// because the labeled `WF_vars(Next)` is applied (TLC: 3 distinct states, holds).
#[test]
fn test_should_pass_labels_on_temporal_formulas() {
    let path = Path::new(
        "test_cases/should_pass/labels_on_temporal_formulas/labels_on_temporal_formulas.tla",
    );
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("labels_on_temporal_formulas.tla should pass, got: {other:?}"),
    }
}

/// A labeled liveness property that does not hold is reported as violated, as TLC
/// reports it.
#[test]
fn test_should_violate_label_on_violated_property() {
    let path = Path::new(
        "test_cases/should_violate/label_on_violated_property/label_on_violated_property.tla",
    );
    let result = check_spec_file(path);
    assert!(
        matches!(result, CheckResult::LivenessViolation(..)),
        "got: {result:?}"
    );
}

fn generation_case(name: &str) -> String {
    format!("test_cases/should_violate/check_on_generation/{name}.tla")
}

fn last_x(trace: &[tla_checker::ast::State]) -> Value {
    trace
        .last()
        .map(|state| state.values[0].clone())
        .expect("trace has a state")
}

/// A state's invariants are checked when the state is generated, as in TLC: the
/// successor `x = 1` breaks `Inv` before the successor `x = 2` breaks the action
/// property, so TLC reports `Inv`.
#[test]
fn test_invariant_checked_before_action_property() {
    let path = generation_case("invariant_before_action_property");
    match check_spec_file(Path::new(&path)) {
        CheckResult::InvariantViolation(cex, _) => {
            assert_eq!(cex.violated_invariant, 0);
            assert_eq!(last_x(&cex.trace), Value::Int(1));
        }
        other => panic!("unexpected result: {other:?}"),
    }
}

/// `x = 2` is generated, and breaks `InvA`, before the deeper `x = 10` outside the
/// `CONSTRAINT` breaks `InvB` (TLC: `InvA`, trace `0 -> 2`).
#[test]
fn test_invariants_checked_in_generation_order() {
    let path = generation_case("generation_order");
    match check_spec_file(Path::new(&path)) {
        CheckResult::InvariantViolation(cex, _) => {
            assert_eq!(cex.violated_invariant, 0);
            assert_eq!(cex.trace.len(), 2);
            assert_eq!(last_x(&cex.trace), Value::Int(2));
        }
        other => panic!("unexpected result: {other:?}"),
    }
}

/// A state outside the `CONSTRAINT` is checked every time a transition reaches it:
/// `x = 2` is reached from both initial states, two violations under `--continue`
/// as in TLC `-continue`.
#[test]
fn test_state_outside_constraint_checked_on_every_transition() {
    let path = generation_case("outside_constraint_each_time");
    let config = CheckerConfig {
        continue_on_violation: true,
        ..Default::default()
    };
    match check_spec_file_with_config(Path::new(&path), config) {
        CheckResult::Ok(stats) => assert_eq!(stats.violation_count, 2),
        other => panic!("unexpected result: {other:?}"),
    }
}

/// `x = 7` is outside the `CONSTRAINT`: generated at level 2 it satisfies `Inv`, generated
/// again at level 4 it violates it (TLC: violated, trace of 4 states).
#[test]
fn test_state_outside_constraint_rechecked_at_its_level() {
    let path = generation_case("outside_constraint_level");
    match check_spec_file(Path::new(&path)) {
        CheckResult::InvariantViolation(cex, _) => {
            assert_eq!(cex.trace.len(), 4);
            assert_eq!(last_x(&cex.trace), Value::Int(7));
        }
        other => panic!("unexpected result: {other:?}"),
    }
}

/// The `CONSTRAINT` is evaluated on a successor before the action properties: `h[4]`
/// fails before `[][x' < 4]_x` is violated, as in TLC.
#[test]
fn test_constraint_evaluated_before_action_property() {
    let path = generation_case("constraint_before_action_property");
    match check_spec_file(Path::new(&path)) {
        CheckResult::SuccessorError(check, _, trace, ..) => {
            assert_eq!(check, tla_checker::checker::SuccessorCheck::Constraint);
            assert_eq!(last_x(&trace), Value::Int(4));
        }
        other => panic!("unexpected result: {other:?}"),
    }
}

/// An initial state's invariants are checked before the refinement's `Init`: `x = 5`
/// violates both, TLC reports the invariant.
#[test]
fn test_invariant_checked_before_refinement_init() {
    let path = generation_case("invariant_before_refinement_init");
    let config = CheckerConfig {
        check_refinement: Some(Arc::from("A")),
        ..Default::default()
    };
    match check_spec_file_with_config(Path::new(&path), config) {
        CheckResult::InvariantViolation(cex, _) => {
            assert_eq!(cex.trace.len(), 1);
            assert_eq!(last_x(&cex.trace), Value::Int(5));
        }
        other => panic!("unexpected result: {other:?}"),
    }
}

/// `--check-refinement` checks a step to a successor outside the `CONSTRAINT` too:
/// `1 -> 3` is not an abstract step (TLC: the action property is violated).
#[test]
fn test_refinement_step_checked_outside_constraint() {
    let path = generation_case("refinement_step_outside_constraint");
    let config = CheckerConfig {
        check_refinement: Some(Arc::from("A")),
        ..Default::default()
    };
    match check_spec_file_with_config(Path::new(&path), config) {
        CheckResult::RefinementViolation(violation, _) => {
            assert!(!violation.at_init);
            assert_eq!(last_x(&violation.trace), Value::Int(3));
        }
        other => panic!("unexpected result: {other:?}"),
    }
}

/// An invariant reads `TLCGet("distinct")`, `TLCGet("level")` and `TLCGet("queue")` as
/// they stand when its state is generated, as in TLC: the states found so far, the new
/// one included, the state's own level, and the queue without a new successor but with
/// a new initial state (TLC: 8 distinct states, holds).
#[test]
fn test_invariant_reads_the_stats_at_generation() {
    let path = Path::new("test_cases/should_pass/check_on_generation/generation_stats.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 8),
        other => panic!("unexpected result: {other:?}"),
    }
}

/// The first violated invariant stops the check before a later invariant is
/// evaluated: `InvA` fails at `x = 2`, where `InvB` is not a boolean (TLC: `InvA`).
#[test]
fn test_violated_invariant_reported_before_a_later_invariant_error() {
    let path = generation_case("violation_before_invariant_error");
    match check_spec_file(Path::new(&path)) {
        CheckResult::InvariantViolation(cex, _) => {
            assert_eq!(cex.violated_invariant, 0);
            assert_eq!(last_x(&cex.trace), Value::Int(2));
        }
        other => panic!("unexpected result: {other:?}"),
    }
}

/// The DOT export of a violation found when its state is generated marks that state
/// and keeps the edge into it: on an initial state (`x = 5`) and on a successor
/// (`x = 2`, reached from `x = 1`).
#[test]
fn test_dot_export_of_violation_at_generation() {
    let cases = [
        ("invariant_before_refinement_init", "x=5", None),
        ("generation_order", "x=2", Some("s0 -> s2")),
    ];
    for (name, error_label, edge) in cases {
        let path = generation_case(name);
        let config = CheckerConfig {
            export_dot_string: true,
            ..Default::default()
        };
        let stats = match check_spec_file_with_config(Path::new(&path), config) {
            CheckResult::InvariantViolation(_, stats) => stats,
            other => panic!("{name}: unexpected result: {other:?}"),
        };
        let dot = stats.dot_graph.expect("DOT graph exported");
        let error_line = dot
            .lines()
            .find(|line| line.contains(error_label))
            .unwrap_or_else(|| panic!("{name}: no node {error_label} in {dot}"));
        assert!(error_line.contains("color=red"), "{name}: {error_line}");
        if let Some(edge) = edge {
            assert!(dot.contains(edge), "{name}: no edge {edge} in {dot}");
        }
    }
}

/// `TLCGet("generated")` counts the initial states and every successor generated so
/// far, the one being checked included, as in TLC; an initial-state predicate of a
/// `PROPERTY` reads `TLCGet("level") = 1`; a `CONSTRAINT` reads the stats of the last
/// generated state whether or not the spec has invariants, and `TLCGet("level")` as
/// the level of the state it constrains; and `TLCGet("diameter")` grows only with
/// states kept within the `CONSTRAINT`. A `CONSTRAINT` reads `generated` with its own
/// state counted, the queue as it stands, and a diameter of at least 1 (TLC: 6, 4, 2,
/// 3, 12, 2, 5 and 3 distinct states, holds).
#[test]
fn test_generated_and_initial_property_level_as_in_tlc() {
    let cases = [
        ("generation_generated", 6),
        ("initial_property_level", 4),
        ("constraint_reads_generation_stats", 2),
        ("diameter_outside_constraint", 3),
        ("constraint_reads_state_level", 12),
        ("constraint_reads_generated", 2),
        ("constraint_reads_queue", 5),
        ("constraint_reads_diameter", 3),
    ];
    for (name, states) in cases {
        let path = format!("test_cases/should_pass/check_on_generation/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, states, "{name}"),
            other => panic!("{name}: unexpected result: {other:?}"),
        }
    }
}

/// An action property reads `TLCGet("generated")` with the step being checked counted,
/// also on a step into a state already seen (TLC: `Prop` violated on the step 1 -> 0).
#[test]
fn test_action_property_reads_generated_on_a_seen_state() {
    let path = generation_case("action_property_reads_generated");
    match check_spec_file(Path::new(&path)) {
        CheckResult::PropertyViolation(violation, _) => {
            assert_eq!(violation.trace.len(), 3, "{violation:?}");
        }
        other => panic!("unexpected result: {other:?}"),
    }
}

/// With `--continue`, a state counts once, for the first invariant it violates, as
/// TLC `-continue` reports it (TLC: `InvA` once; `InvA` once and `InvB` twice).
#[test]
fn test_continue_counts_the_first_violated_invariant_per_state() {
    let cases = [
        ("continue_first_violation", 1, vec![("InvA", 1)]),
        (
            "continue_first_violation_outside_constraint",
            3,
            vec![("InvA", 1), ("InvB", 2)],
        ),
    ];
    for (name, total, by_invariant) in cases {
        let path = generation_case(name);
        let config = CheckerConfig {
            continue_on_violation: true,
            allow_deadlock: true,
            ..Default::default()
        };
        let stats = match check_spec_file_with_config(Path::new(&path), config) {
            CheckResult::Ok(stats) => stats,
            other => panic!("{name}: unexpected result: {other:?}"),
        };
        assert_eq!(stats.violation_count, total, "{name}");
        for (invariant, count) in by_invariant {
            let recorded = stats
                .violations_by_invariant
                .iter()
                .find(|(n, _)| n.as_deref() == Some(invariant))
                .map(|(_, c)| *c);
            assert_eq!(recorded, Some(count), "{name}: {invariant}");
        }
    }
}

/// A violation reports the depth of the deepest state kept so far, including the
/// violating state when it is new and states generated before it still on the
/// queue; a state outside the `CONSTRAINT` or a step back to a state already seen
/// does not deepen the search (TLC: "The depth of the complete state graph search
/// is" 5, 3, 5, 3, 3 and 3).
#[test]
fn test_violation_reports_the_depth_of_the_violating_state() {
    let cases = [
        ("violation_depth", 5),
        ("violation_depth_outside_constraint", 3),
        ("violation_depth_action_property", 5),
        ("violation_depth_seen_state", 3),
        ("violation_depth_after_new_sibling", 3),
        ("violation_depth_outside_constraint_after_new_sibling", 3),
    ];
    for (name, depth) in cases {
        let path = generation_case(name);
        let stats = match check_spec_file(Path::new(&path)) {
            CheckResult::InvariantViolation(_, stats) => stats,
            CheckResult::PropertyViolation(_, stats) => stats,
            other => panic!("{name}: unexpected result: {other:?}"),
        };
        assert_eq!(stats.max_depth_reached, depth, "{name}");
    }
}

/// A line-leading `/\` or `\/` at or left of a junction list's bullet, but right of
/// any enclosing bullet, continues the expression as an infix operator applied to
/// the whole list, as in SANY: after a list in an `IF` branch, in a junction-list
/// item, and after a `\/` list (TLC: the distinct state counts below, no error).
#[test]
fn test_should_pass_list_continued_by_infix() {
    let cases = [
        ("if_branch_and", 3),
        ("if_branch_in_and_item", 4),
        ("and_list_in_or_item", 2),
        ("nested_and_list", 2),
        ("and_at_or_bullet", 2),
        ("or_left_of_or_bullet", 3),
        ("else_branch", 10),
    ];
    for (name, states) in cases {
        let path =
            format!("test_cases/should_pass/list_continued_by_infix/list_continued_{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, states, "{name}"),
            other => panic!("{name}: {other:?}"),
        }
    }
}

/// A list continued by `/\` and then `\/`, or by `\/` whose operand goes on with
/// `/\` (a bulleted `/\` operand included, in a definition or an `IF` branch, and
/// the `/\` list right of an infix `\/`), mixes the two operators without
/// parentheses; SANY rejects these layouts with a precedence conflict, reported
/// here from the first of the two operators.
#[test]
fn test_should_error_list_continued_mixed_junctions() {
    let cases = [
        ("and_then_or", 7),
        ("or_then_and_operand", 7),
        ("and_list_then_or", 7),
        ("or_operand_list_then_and", 7),
        ("if_branch_or_operand_list_then_and", 6),
        ("if_branch_and_then_or", 6),
        ("infix_or_and_list_then_and", 8),
        ("line_leading_or_and_list_then_and", 9),
    ];
    for (name, line) in cases {
        let path = format!("test_cases/should_error/list_continued_mixed_junctions/{name}.tla");
        let message = format!("{:?}", check_spec_file(Path::new(&path)));
        assert!(
            message.contains(&format!("line {line}")) && message.contains("precedence conflict"),
            "{name}: {message}"
        );
    }
}

/// The columns of a junction list's bullets decide its items inside brackets as
/// outside them, an operator at or left of the bullet applies to the whole list,
/// and a tab advances to the next multiple of 8, as in SANY (TLC: the distinct
/// state counts below, over the 32 values of five BOOLEAN variables).
#[test]
fn test_should_pass_junction_columns() {
    let cases = [
        ("and_list_in_parens", 6),
        ("and_left_of_or_list_in_parens", 12),
        ("equals_left_of_and_list", 16),
        ("in_left_of_or_list", 8),
        ("equals_then_and", 8),
        ("implies_right_of_bullet_in_parens", 12),
        ("or_at_and_bullet_in_parens", 20),
        ("quantifier_body_in_parens", 14),
        ("if_condition_in_parens", 13),
        ("closing_paren_left_of_list", 8),
        ("or_list_continued_twice", 30),
        ("or_list_continued_twice_in_and_item", 15),
        ("tab_and_spaces", 18),
        ("tab_after_spaces", 18),
        ("land_at_bullet", 8),
        ("land_at_bullet_then_implies", 28),
        ("land_at_bullet_selected", 8),
        ("land_in_parens", 4),
        ("land_operator_call", 4),
        ("lor_at_bullet", 24),
    ];
    for (name, states) in cases {
        let path = format!("test_cases/should_pass/junction_columns/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, states, "{name}"),
            other => panic!("{name}: {other:?}"),
        }
    }
}

/// Every token of a junction-list item is right of the item's bullet, also what
/// closes or continues a construct the item opens; SANY rejects these modules.
#[test]
fn test_should_error_junction_columns() {
    let cases = [
        ("closing_paren", "`)`", 6),
        ("closing_paren_at_bullet", "`)`", 6),
        ("comma", "`,`", 6),
        ("then", "`THEN`", 6),
        ("else", "`ELSE`", 6),
        ("in", "`IN`", 6),
        ("let_definition", "identifier `q`", 6),
        ("operand", "identifier `b`", 6),
        ("bullet_in_braces", "`/\\`", 6),
    ];
    for (name, token, line) in cases {
        let path = format!("test_cases/should_error/junction_columns/{name}.tla");
        let message = format!("{:?}", check_spec_file(Path::new(&path))).replace("\\\\", "\\");
        assert!(
            message.contains(&format!("{token} is not indented past the bullet"))
                && message.contains(&format!("line {line}")),
            "{name}: {message}"
        );
    }
}

/// `\land` and `\lor` are infix operators and never bullets; SANY rejects both.
#[test]
fn test_should_error_list_started_by_a_keyword_junction() {
    for (name, position) in [
        ("land_starts_list", "line 5, column 3: unexpected `\\land`"),
        ("lor_starts_list", "line 5, column 5: unexpected `\\lor`"),
    ] {
        let path = format!("test_cases/should_error/junction_columns/{name}.tla");
        let message = format!("{:?}", check_spec_file(Path::new(&path))).replace("\\\\", "\\");
        assert!(message.contains(position), "{name}: {message}");
    }
}

#[test]
fn test_should_error_empty_junction_list_item() {
    let path = "test_cases/should_error/junction_columns/bullet_of_other_kind.tla";
    let message = format!("{:?}", check_spec_file(Path::new(path)));
    assert!(
        message.contains("line 6, column 3: the junction list item of this bullet is empty"),
        "{message}"
    );
}

#[test]
fn test_should_error_precedence_conflicts() {
    let cases = [
        ("mod_then_plus", "`%` and `+`", 4),
        ("and_then_or_one_line", "`/\\` and `\\/`", 4),
        ("unchanged_then_eq", "`UNCHANGED` and `=`", 3),
        ("times_then_div", "`*` and `\\div`", 4),
        ("power_chain", "`^` and `^`", 4),
        ("implies_chain", "`=>` and `=>`", 3),
        ("times_negative", "`*` and `-`", 4),
        ("cup_then_cap", "`\\cup` and `\\cap`", 3),
        ("range_chain", "`..` and `..`", 4),
        ("subset_then_cup", "`SUBSET` and `\\cup`", 3),
        ("union_then_minus", "`UNION` and `\\`", 3),
        ("domain_then_range", "`DOMAIN` and `..`", 4),
        ("and_list_continued_by_or_then_and", "`\\/` and `/\\`", 10),
        ("or_operand_list_then_or_and", "`\\/` and `/\\`", 11),
        (
            "if_branch_or_list_continued_by_and_then_or",
            "`/\\` and `\\/`",
            9,
        ),
        (
            "exists_body_or_list_continued_by_and_then_or",
            "`/\\` and `\\/`",
            9,
        ),
        (
            "exists_body_or_and_list_continued_by_and",
            "`\\/` and `/\\`",
            8,
        ),
    ];
    for (name, operators, line) in cases {
        let path = format!("test_cases/should_error/precedence_conflicts/{name}.tla");
        let message = format!("{:?}", check_spec_file(Path::new(&path))).replace("\\\\", "\\");
        assert!(
            message.contains(&format!("precedence conflict between {operators}"))
                && message.contains(&format!("line {line}")),
            "{name}: {message}"
        );
    }
}

#[test]
fn test_should_pass_precedence_accepted() {
    for (name, states) in [
        ("arithmetic_ranges", 4),
        ("set_ranges", 3),
        ("junction_lists", 13),
    ] {
        let path = format!("test_cases/should_pass/precedence_accepted/{name}.tla");
        let result = check_spec_file(Path::new(&path));
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == states),
            "{name}.tla: expected {states} states, got: {result:?}"
        );
    }
}

/// `..` binds tighter than `\cup`, `\cap` and `\`, and every infix operator
/// nests by its SANY precedence range: `1..2 \cup 4..5` is `(1..2) \cup (4..5)`,
/// `{<<1, 1>>} \cup {2} \X {3}` takes the product first, `7 % 2 * 3` is
/// `7 % (2 * 3)`, and user-defined `\prec`, `\star`, `\uplus` and `^^` rank as in
/// SANY (#500); a module may define `$`, at SANY's 9-13. `SUBSET` and `UNION`
/// take the operators above 8 and `DOMAIN` those above 9, as in SANY since
/// tlaplus 417491e: `SUBSET {1} \X {2}` is `SUBSET ({1} \X {2})` and
/// `SUBSET 1 .. 3` is `SUBSET (1 .. 3)` (#505). TLC: 4, 2, 3 and 1 distinct
/// states.
#[test]
fn test_should_pass_operator_precedence_ranges() {
    for (name, states) in [
        ("range_operands", 4),
        ("operator_ranges", 2),
        ("dollar_infix", 3),
        ("prefix_set_ranges", 1),
    ] {
        let path = format!("test_cases/should_pass/precedence_accepted/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.states_explored == states),
                "{name}.tla, inference engine: {inference}: TLC finds {states} distinct states, got: {result:?}"
            );
        }
    }
}

/// An equality under `=>` assigns its variable when the premise holds, as TLC
/// evaluates `A => B` in `Init` and `Next`: `A` is evaluated, and `B` assigns only
/// when it is TRUE (TLC: 2 and 4 distinct states, no error). The inference engine
/// finds the `Next` successors; its `Init` takes no candidates from an implication.
#[test]
fn test_should_pass_implication_assigns() {
    let cases = [
        ("implication_assigns_init", 2, false),
        ("implication_assigns_next", 4, true),
    ];
    for (name, states, inference_too) in cases {
        let path = format!("test_cases/should_pass/implication_assigns/{name}.tla");
        let engines: &[bool] = if inference_too {
            &[false, true]
        } else {
            &[false]
        };
        for &use_inference_engine in engines {
            let config = CheckerConfig {
                use_inference_engine,
                ..Default::default()
            };
            match check_loaded(Path::new(&path), config) {
                CheckResult::Ok(stats) => assert_eq!(stats.states_explored, states, "{name}"),
                other => panic!("{name}, inference engine {use_inference_engine}: {other:?}"),
            }
        }
    }
}

/// `<<A>>_v` is an action, an `A` step that changes `v`, wherever an action may
/// appear: in `Next` and under `ENABLED` (TLC: 3 distinct states, holds).
#[test]
fn test_should_pass_angle_action_next() {
    let path = Path::new("test_cases/should_pass/angle_action_next/angle_action_next.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
            other => panic!("inference engine {use_inference_engine}: {other:?}"),
        }
    }
}

/// `WF_vars(A)` with an `A` that leaves a variable of `vars` unassigned is an
/// error under both engines, as in TLC, which fails evaluating `vars` on the
/// successor.
#[test]
fn test_should_error_fairness_subscript_on_unassigned_variable() {
    let path = Path::new("test_cases/should_error/liveness_error.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::LivenessError(error, _) => assert!(
                error.error.to_string().contains("leaves y unassigned"),
                "inference engine {use_inference_engine}: {}",
                error.error
            ),
            other => panic!("inference engine {use_inference_engine}: {other:?}"),
        }
    }
}

/// `<<A>>_v` whose subscript is an operator parameter or a `LET` name primes the
/// expression the name stands for, in fairness, action properties and `ENABLED`;
/// and `WF` of an action that is not a disjunct of `Next` is checked under the
/// inference engine too (TLC: 6 and 2 distinct states, no error).
#[test]
fn test_should_pass_angle_action_bound_subscript_and_fairness_outside_next() {
    let cases = [
        ("angle_action_bound_subscript", 6),
        ("fairness_outside_next", 2),
    ];
    for (name, states) in cases {
        let path = format!("test_cases/should_pass/angle_action_next/{name}.tla");
        for use_inference_engine in [false, true] {
            let config = CheckerConfig {
                use_inference_engine,
                ..Default::default()
            };
            match check_loaded(Path::new(&path), config) {
                CheckResult::Ok(stats) => assert_eq!(stats.states_explored, states, "{name}"),
                other => panic!("{name}, inference engine {use_inference_engine}: {other:?}"),
            }
        }
    }
}

fn incomparable_message(result: &CheckResult) -> Option<String> {
    match result {
        CheckResult::InvariantError(
            error @ tla_checker::eval::EvalError::Incomparable { .. },
            ..,
        )
        | CheckResult::InitError(error @ tla_checker::eval::EvalError::Incomparable { .. }, _)
        | CheckResult::NextError(error @ tla_checker::eval::EvalError::Incomparable { .. }, ..) => {
            Some(error.to_string())
        }
        _ => None,
    }
}

/// Comparing values of kinds TLC cannot compare (`=`, `#`, `\in`, `\notin`, in an
/// invariant, `Init`, `Next` and a recursive function) is TLC's error, under both
/// engines, not FALSE (#284, #191). TLC 2026.10.03 stops on each with the message
/// checked.
#[test]
fn test_should_error_comparing_values_of_different_kinds() {
    for (name, message) in [
        (
            "equality_integer_with_set",
            "Attempted to check equality of integer 1 with non-integer: {1}",
        ),
        (
            "equality_string_with_sequence",
            "Attempted to check equality of string \"\" with non-string: <<>>",
        ),
        (
            "equality_boolean_with_integer",
            "Attempted to compare equality of boolean TRUE with non-boolean: 1",
        ),
        (
            "equality_sequence_with_set",
            "Attempted to check equality of the function <<>> with the value: {}",
        ),
        (
            "equality_set_with_integer",
            "Attempted to check equality of the set {1} with the value: 1",
        ),
        (
            "equality_record_with_tuple",
            "Attempted to check equality of string \"a\" with non-string: 1",
        ),
        (
            "equality_nested_kinds",
            "Attempted to check equality of string \"a\" with non-string: 1",
        ),
        (
            "inequality_kinds",
            "Attempted to check equality of integer 1 with non-integer: \"a\"",
        ),
        (
            "membership_kinds",
            "Attempted to check equality of the function <<>> with the value: \"a\"",
        ),
        (
            "nonmembership_kinds",
            "Attempted to check equality of string \"a\" with non-string: 1",
        ),
        (
            "membership_string_set_kinds",
            "Attempted to check if the value: 1 is an element of STRING.",
        ),
        (
            "membership_seq_kinds",
            "Attempted to check if the value: \"ab\" is an element of a Seq.",
        ),
        (
            "equality_kinds_recursive",
            "Attempted to check equality of integer 0 with non-integer: \"a\"",
        ),
        (
            "equality_function_domain_kinds",
            "Attempted to check equality of integer 1 with non-integer: \"a\"",
        ),
        (
            "membership_interval_kinds",
            "Attempted to check if the value: \"a\" is in the integer interval 1..3",
        ),
        (
            "membership_function_set_kinds",
            "Attempted to check if 1 which is not a TLC function value, is in the set of functions",
        ),
        (
            "membership_record_set_kinds",
            "Attempted to check if non-record 1 is in the set of records",
        ),
        (
            "equality_records_every_field_kinds",
            "Attempted to check equality of integer 1 with non-integer: \"a\"",
        ),
        (
            "membership_operand_kinds_in_init",
            "Attempted to check equality of integer 1 with non-integer: \"a\"",
        ),
        (
            "membership_operand_kinds_in_next",
            "Attempted to check equality of integer 1 with non-integer: \"a\"",
        ),
        (
            "membership_union_operand_kinds",
            "Attempted to check equality of integer 1 with non-integer: \"a\"",
        ),
        (
            "membership_union_right_operand_kinds",
            "Attempted to check equality of integer 1 with non-integer: \"a\"",
        ),
    ] {
        let path = format!("test_cases/should_error/{name}.tla");
        for use_inference_engine in [false, true] {
            let config = CheckerConfig {
                use_inference_engine,
                ..Default::default()
            };
            let result = check_loaded(Path::new(&path), config);
            assert_eq!(
                incomparable_message(&result).as_deref(),
                Some(message),
                "{name} (inference engine: {use_inference_engine}): {result:?}"
            );
        }
    }
}

/// Comparisons of values of different kinds in `Init` and `Next`: TLC's error on
/// the default engine. The inference engine tests every candidate value against
/// the whole predicate and cannot tell an assignment from a comparison, so it
/// takes them as FALSE instead.
#[test]
fn test_should_error_comparing_values_of_different_kinds_in_init_and_next() {
    for (name, message) in [
        (
            "equality_kinds_in_init",
            "Attempted to check equality of integer 0 with non-integer: \"z\"",
        ),
        (
            "equality_kinds_in_next",
            "Attempted to check equality of integer 1 with non-integer: \"z\"",
        ),
        (
            "equality_kinds_init_constraint",
            "Attempted to check equality of string \"a\" with non-string: <<1>>",
        ),
    ] {
        let path = format!("test_cases/should_error/{name}.tla");
        let result = check_loaded(Path::new(&path), CheckerConfig::default());
        assert_eq!(
            incomparable_message(&result).as_deref(),
            Some(message),
            "{name}: {result:?}"
        );
    }
}

/// Comparisons TLC makes without an error: a model value with anything, a
/// sequence with a function on `1..n`, a record with a function on strings,
/// functions or sets of different sizes, a first differing pair of the same kind,
/// and `Init`/`Next` assigning values of different kinds in separate disjuncts
/// (TLC: 2 distinct states, under both engines).
#[test]
fn test_should_pass_comparisons_tlc_allows() {
    let path = Path::new("test_cases/should_pass/equality_kinds_allowed.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
            other => panic!(
                "equality_kinds_allowed.tla (inference engine: {use_inference_engine}) should pass, got: {other:?}"
            ),
        }
    }
}

/// TLC compares two functions' domains, and two records' field names, before
/// their values, and pairs the members of two sets (and domains) in its own
/// order, by size first: values of different kinds under different domains, or
/// paired only by `Ord`, are unequal, not an error, including when the default
/// engine compares an assigned variable (TLC: 2 distinct states).
#[test]
fn test_should_pass_comparisons_decided_by_domains_and_tlc_order() {
    let path = Path::new("test_cases/should_pass/equality_kinds_domains.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
            other => panic!(
                "equality_kinds_domains.tla (inference engine: {use_inference_engine}) should pass, got: {other:?}"
            ),
        }
    }
}

#[test]
fn test_should_pass_comparisons_paired_by_model_values_and_string_order() {
    let path = Path::new("test_cases/should_pass/equality_kinds_member_order.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
            other => panic!(
                "equality_kinds_member_order.tla (inference engine: {use_inference_engine}) should pass, got: {other:?}"
            ),
        }
    }
}

#[test]
fn test_should_pass_comparisons_unequal_in_some_part_whatever_the_order() {
    let path = Path::new("test_cases/should_pass/equality_kinds_order_free.tla");
    for use_inference_engine in [false, true] {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        match check_loaded(path, config) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
            other => panic!(
                "equality_kinds_order_free.tla (inference engine: {use_inference_engine}) should pass, got: {other:?}"
            ),
        }
    }
}

#[test]
fn test_should_pass_comparisons_whose_error_depends_on_tlc_order() {
    for name in [
        "equality_kinds_missed_tuple_order",
        "equality_kinds_missed_model_value_order",
    ] {
        let path = format!("test_cases/should_pass/{name}.tla");
        for use_inference_engine in [false, true] {
            let config = CheckerConfig {
                use_inference_engine,
                ..Default::default()
            };
            match check_loaded(Path::new(&path), config) {
                CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
                other => panic!(
                    "{name}.tla (inference engine: {use_inference_engine}) is unequal in a part, so FALSE where TLC's order finds an error first, got: {other:?}"
                ),
            }
        }
    }
}

#[test]
fn test_should_pass_candidates_compared_with_another_kind_through_parameters_and_lets() {
    for name in [
        "equality_kinds_inference_init_parameter",
        "equality_kinds_inference_next_let",
    ] {
        let path = format!("test_cases/should_pass/{name}.tla");
        for use_inference_engine in [false, true] {
            let config = CheckerConfig {
                use_inference_engine,
                ..Default::default()
            };
            match check_loaded(Path::new(&path), config) {
                CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
                other => panic!(
                    "{name}.tla (inference engine: {use_inference_engine}) should pass, got: {other:?}"
                ),
            }
        }
    }
}

const BOTH_LIVENESS_ENGINES: [tla_checker::checker::LivenessEngine; 2] = [
    tla_checker::checker::LivenessEngine::Tableau,
    tla_checker::checker::LivenessEngine::Legacy,
];

fn check_with_engine(path: &str, engine: tla_checker::checker::LivenessEngine) -> CheckResult {
    let config = CheckerConfig {
        liveness_engine: engine,
        ..Default::default()
    };
    check_spec_file_with_config(Path::new(path), config)
}

#[test]
fn test_should_pass_property_naming_an_instance_spec() {
    let cases = [
        ("RefinementRepro", 2),
        ("RefinementMapped", 6),
        ("RefinementParameterized", 9),
    ];
    for (name, states) in cases {
        let path = format!("test_cases/should_pass/refinement_instance/{name}.tla");
        for engine in BOTH_LIVENESS_ENGINES {
            match check_with_engine(&path, engine) {
                CheckResult::Ok(stats) => {
                    assert_eq!(stats.states_explored, states, "{name} {engine:?}")
                }
                other => panic!("{name} {engine:?}: TLC finds no error, got: {other:?}"),
            }
        }
    }
    let path = "test_cases/should_pass/refinement_instance/RefinementFair.tla";
    match check_with_engine(path, tla_checker::checker::LivenessEngine::Tableau) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 6),
        other => panic!("RefinementFair: TLC finds no error, got: {other:?}"),
    }
}

#[test]
fn test_should_violate_safety_part_of_an_instance_spec() {
    use tla_checker::checker::PropertyViolationKind;
    let cases = [
        ("RefinementStep", PropertyViolationKind::Action, 2),
        ("RefinementParameterized", PropertyViolationKind::Action, 4),
        ("RefinementInit", PropertyViolationKind::Init, 1),
    ];
    for (name, kind, trace) in cases {
        let path = format!("test_cases/should_violate/refinement_instance/{name}.tla");
        for engine in BOTH_LIVENESS_ENGINES {
            match check_with_engine(&path, engine) {
                CheckResult::PropertyViolation(violation, _) => {
                    assert_eq!(
                        violation.property.as_ref(),
                        "Refinement",
                        "{name} {engine:?}"
                    );
                    assert_eq!(violation.kind, kind, "{name} {engine:?}");
                    assert_eq!(violation.trace.len(), trace, "{name} {engine:?}");
                }
                other => {
                    panic!("{name} {engine:?}: TLC reports Refinement violated, got: {other:?}")
                }
            }
        }
    }
}

#[test]
fn test_should_violate_fairness_of_an_instance_spec() {
    let path = "test_cases/should_violate/refinement_instance/RefinementFairness.tla";
    let result = check_with_engine(path, tla_checker::checker::LivenessEngine::Tableau);
    assert!(
        matches!(result, CheckResult::LivenessViolation(..)),
        "TLC reports Refinement violated by stuttering, got: {result:?}"
    );
}

#[test]
fn test_qualified_name_as_action_subscript() {
    let fair = "test_cases/should_pass/qualified_subscript/QualifiedSubscriptFairness.tla";
    let boxed = "test_cases/should_violate/qualified_subscript/QualifiedSubscriptBox.tla";
    for engine in BOTH_LIVENESS_ENGINES {
        match check_with_engine(fair, engine) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3, "{engine:?}"),
            other => panic!("{engine:?}: TLC finds no error, got: {other:?}"),
        }
        match check_with_engine(boxed, engine) {
            CheckResult::PropertyViolation(violation, _) => {
                assert_eq!(violation.trace.len(), 4, "{engine:?}")
            }
            other => panic!("{engine:?}: TLC reports Prop violated, got: {other:?}"),
        }
    }
}

/// `ENABLED` and fairness written in an instanced module bind the module's own
/// variables, also when the `WITH` maps them to expressions (#533): TLC finds no
/// error in each of these refinements, with 4 distinct states.
#[test]
fn test_should_pass_fairness_of_an_instance_mapping_variables_to_expressions() {
    let cases = [
        "RefinementExprFair",
        "RefinementTuple",
        "RefinementWeakFairness",
        "RefinementParameterizedExpr",
    ];
    for name in cases {
        let path = format!("test_cases/should_pass/refinement_instance/{name}.tla");
        match check_with_engine(&path, tla_checker::checker::LivenessEngine::Tableau) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4, "{name}"),
            other => panic!("{name}: TLC finds no error, got: {other:?}"),
        }
    }
}

/// The fairness of the abstract spec is enabled over its own variables but never
/// taken, or (`RefinementStrongFairness`) enabled infinitely often and never
/// taken: TLC reports `Refinement` violated (#533). In `RefinementShadowedLet*`
/// the action names an operator parameter, a quantified name or a `LET` name
/// `Foo`, also of a `RECURSIVE` operator the action calls, which shadows the
/// module's definition `Foo` of an instance a `LET` declares, so the fairness
/// is not over that instance. In `RefinementInfix` the action applies an infix
/// operator of the module.
#[test]
fn test_should_violate_fairness_of_an_instance_mapping_variables_to_expressions() {
    let cases = [
        "RefinementMappedFairness",
        "RefinementUnnamed",
        "RefinementRecord",
        "RefinementStrongFairness",
        "RefinementParameterizedConstant",
        "RefinementShadowedLetParameter",
        "RefinementShadowedLetQuantifier",
        "RefinementShadowedLetLet",
        "RefinementShadowedLetUnnamed",
        "RefinementShadowedLetRecursive",
        "RefinementInfix",
    ];
    for name in cases {
        let path = format!("test_cases/should_violate/refinement_instance/{name}.tla");
        match check_with_engine(&path, tla_checker::checker::LivenessEngine::Tableau) {
            CheckResult::LivenessViolation(violation, _) => {
                assert_eq!(violation.property, "Refinement", "{name}")
            }
            other => panic!("{name}: TLC reports Refinement violated, got: {other:?}"),
        }
    }
}

/// `ENABLED` in an instanced module, read through an invariant or an operator
/// argument, binds the module's own variables (#533), also in an infix
/// operator's definition (`EnabledInfix`), and leaves a constant named like an
/// infix operator of the module to its substitution
/// (`EnabledConstantNamedLikeOperator`, `CONSTANT prec` with `a \prec b`), and
/// an operator parameter, quantified name or `LET` name to its binder where the
/// module defines that name later, as an instance a `LET` declares or otherwise
/// (`EnabledBoundNamedLikeDefinition`). TLC finds no error, with these distinct
/// states.
#[test]
fn test_should_pass_enabled_over_the_variables_of_an_instance() {
    for (name, states) in [
        ("EnabledFunction", 3),
        ("EnabledConstant", 3),
        ("PrimedArgument", 4),
        ("EnabledInfix", 3),
        ("EnabledConstantNamedLikeOperator", 3),
        ("EnabledBoundNamedLikeDefinition", 3),
    ] {
        let path = format!("test_cases/should_pass/instance_enabled/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, states, "{name}"),
            other => panic!("{name}: TLC finds no error, got: {other:?}"),
        }
    }
}

/// TLC reports the invariant violated by a trace of this length: `ENABLED` in
/// the instanced module is true where its variables may take any next value
/// (#533), also over an instance a `LET` declares: `EnabledLetInstanceInside`
/// asks whether `J!ANext /\ ~ENABLED J!ANext` can hold.
#[test]
fn test_should_violate_enabled_over_the_variables_of_an_instance() {
    for (name, trace) in [
        ("EnabledMappedToConstant", 1),
        ("EnabledNested", 2),
        ("EnabledLetInstanceInside", 1),
    ] {
        let path = format!("test_cases/should_violate/instance_enabled/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::InvariantViolation(counterexample, _) => {
                assert_eq!(counterexample.trace.len(), trace, "{name}")
            }
            other => panic!("{name}: TLC reports the invariant violated, got: {other:?}"),
        }
    }
}

/// `ENABLED` written in an instanced module whose action is that of an instance
/// the module itself declares (`ENABLED J!ANext` with `J == INSTANCE AbsT WITH
/// y <- q, w <- r`) binds the module's variables `q` and `r`, not the
/// expressions the root maps them to: TLC finds no error, with 2 distinct
/// states, in each of these (`J!ANext` enabled, `J!ANext /\ r' = r` not), for a
/// named, unnamed, `LET` and parameterized instance of the module, a `WITH`
/// through a definition, a path `J!K`, an instance declared in an extended
/// module, also with the `ENABLED` written there (`EnabledExtendedDefinition`),
/// a parameterized `J`, and a module variable named like the root's.
#[test]
fn test_should_pass_enabled_of_an_instance_declared_in_an_instanced_module() {
    for name in [
        "EnabledNamed",
        "EnabledUnnamed",
        "EnabledLet",
        "EnabledParameterized",
        "EnabledPath",
        "EnabledPathUnnamed",
        "EnabledExtends",
        "EnabledExtendsUnnamed",
        "EnabledNestedParameterized",
        "EnabledNestedParameterizedUnnamed",
        "EnabledSameName",
        "EnabledExtendedDefinition",
    ] {
        let path = format!("test_cases/should_pass/nested_instance_enabled/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2, "{name}"),
            other => panic!("{name}: TLC finds no error, got: {other:?}"),
        }
    }
}

/// `WF_<<q, r>>(J!ANext)` written in an instanced module, with `J` an instance
/// the module declares and `q` mapped to a constant: TLC finds no error, with 3
/// distinct states, when the implementation is fair, for a named, parameterized
/// and unnamed instance.
#[test]
fn test_should_pass_fairness_of_an_instance_declared_in_an_instanced_module() {
    for name in ["FairnessNamed", "FairnessParameterized", "FairnessUnnamed"] {
        let path = format!("test_cases/should_pass/nested_instance_enabled/{name}.tla");
        match check_with_engine(&path, tla_checker::checker::LivenessEngine::Tableau) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3, "{name}"),
            other => panic!("{name}: TLC finds no error, got: {other:?}"),
        }
    }
}

/// The same fairness enabled over the module's own variables but never taken
/// (the implementation stutters, or maps every variable to a constant): TLC
/// reports `Ref` violated.
#[test]
fn test_should_violate_fairness_of_an_instance_declared_in_an_instanced_module() {
    for name in [
        "FairnessConstant",
        "FairnessConstantUnnamed",
        "FairnessNamedStutter",
        "FairnessParameterizedStutter",
        "FairnessUnnamedStutter",
    ] {
        let path = format!("test_cases/should_violate/nested_instance_fairness/{name}.tla");
        match check_with_engine(&path, tla_checker::checker::LivenessEngine::Tableau) {
            CheckResult::LivenessViolation(violation, _) => {
                assert_eq!(violation.property, "Ref", "{name}")
            }
            other => panic!("{name}: TLC reports Ref violated, got: {other:?}"),
        }
    }
}

/// An error inside `ENABLED` written in an instanced module (TLC also reports
/// one) names the module's variable `w` as written, not the name `ENABLED`
/// binds it by, and suggests none of those names (`EnabledSuggestion`, where
/// `y'` is bound when `w'` is read).
#[test]
fn test_should_error_enabled_of_an_instance_naming_the_written_variable() {
    for name in ["EnabledUnbound", "EnabledSubscript", "EnabledSuggestion"] {
        let path = format!("test_cases/should_error/instance_enabled_written_name/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::InvariantError(error, ..) => {
                let message = tla_checker::checker::format_eval_error(&error);
                assert!(message.contains("variable `w") || message.contains("variable 'w"));
                assert!(!message.contains('$'), "{name}: {message}");
            }
            other => panic!("{name}: TLC reports an error, got: {other:?}"),
        }
    }
}

/// An operator missing from an instance the instanced module declares, used
/// inside `ENABLED` (TLC rejects the spec), is reported with the instance named
/// as written, not by the twin `ENABLED` reaches it through, and a primed one
/// (`J!w'`) as written, not by the name its prime is evaluated through.
#[test]
fn test_should_error_enabled_of_a_missing_operator_naming_the_written_instance() {
    for (name, expected) in [
        (
            "EnabledMissingOperator",
            "operator Missing not found in instance I!J",
        ),
        (
            "EnabledMissingPrimedOperator",
            "cannot evaluate `I!J!w'`: x has no next-state value here (operator w not found in \
             instance I!J)",
        ),
    ] {
        let path = format!("test_cases/should_error/instance_enabled_missing_operator/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::InvariantError(error, ..) => {
                let message = tla_checker::checker::format_eval_error(&error);
                assert!(message.contains(expected), "{name}: {message}");
                assert!(!message.contains('$'), "{name}: {message}");
            }
            other => panic!("{name}: TLC reports an error, got: {other:?}"),
        }
    }
}

/// `ENABLED` written in an instanced module over an instance a `LET` declares
/// binds that module's variables, as it does over an instance the module
/// declares outside a `LET`: TLC finds no error, with 3 distinct states, for a
/// nested `ENABLED`, one a `LET` names, an `ENABLED` around the `LET`, a
/// parameterized instance and a call that holds the `LET`, in a named, unnamed
/// and parameterized instance of the module (#641). `EnabledLetInstanceOutside`
/// differs from TLC on purpose (CONFORMANCE.md): TLC reports the invariant
/// violated, and finds no error with the same formula under `PROPERTY`
/// (`LetEnabledProperty`) or with `J` declared outside the `LET`.
#[test]
fn test_should_pass_enabled_over_a_let_instance_of_an_instanced_module() {
    for name in [
        "instance_let_enabled/LetEnabledNamed",
        "instance_let_enabled/LetEnabledUnnamed",
        "instance_let_enabled/LetEnabledParameterized",
        "instance_let_enabled/LetEnabledProperty",
        "instance_enabled/EnabledLetInstanceOutside",
    ] {
        let path = format!("test_cases/should_pass/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            match result {
                CheckResult::Ok(stats) => {
                    assert_eq!(stats.distinct_states, 3, "{name}, inference={inference}")
                }
                other => panic!("{name} should pass, inference={inference}, got: {other:?}"),
            }
        }
    }
}

/// `~ENABLED J!ANext` over an instance a `LET` declares in an instanced module
/// is false, so TLC reports the invariant violated by the initial state (#641).
#[test]
fn test_should_violate_negated_enabled_over_a_let_instance_of_an_instanced_module() {
    let path = "test_cases/should_violate/instance_let_enabled/LetEnabledNegated.tla";
    for (inference, result) in check_on_both_engines(path) {
        match result {
            CheckResult::InvariantViolation(counterexample, _) => {
                assert_eq!(counterexample.trace.len(), 1, "inference={inference}")
            }
            other => panic!("inference={inference}: TLC reports a violation, got: {other:?}"),
        }
    }
}

/// A `PROPERTY` with `ENABLED` or fairness over an instance a `LET` declares in
/// a module instanced with a variable mapped to a constant is checked over the
/// module's own variables: TLC reports `Ref` violated in each. In
/// `LetInfixFairnessProperty` the instance is reached through an infix operator
/// of the module.
#[test]
fn test_should_violate_property_through_a_let_instance_of_an_instance() {
    for name in [
        "LetTemporalProperty",
        "LetFairnessProperty",
        "LetInfixFairnessProperty",
    ] {
        let path = format!("test_cases/should_violate/instance_let_enabled/{name}.tla");
        match check_with_engine(&path, tla_checker::checker::LivenessEngine::Tableau) {
            CheckResult::LivenessViolation(violation, _) => {
                assert_eq!(violation.property, "Ref", "{name}")
            }
            other => panic!("{name}: TLC reports `Ref` violated, got: {other:?}"),
        }
    }
}

/// A `SPECIFICATION` whose `WF` comes from an instance that maps a variable to
/// a constant has that fairness evaluated over the instance's own variables,
/// which the legacy engine cannot apply: it refuses the spec rather than
/// report the liveness violation the fairness excludes (TLC finds no error);
/// the tableau engine applies it and finds no error, with 2 distinct states.
#[test]
fn test_should_error_legacy_specification_fairness_of_an_instance() {
    let path = Path::new(
        "test_cases/should_error/instance_specification_fairness/SpecificationFairness.tla",
    );
    match check_with_engine(
        &path.to_string_lossy(),
        tla_checker::checker::LivenessEngine::Tableau,
    ) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        other => panic!("TLC finds no error, got: {other:?}"),
    }
    let input = fs::read_to_string(path).unwrap();
    let mut spec = parse(&input).expect("spec parses");
    tla_checker::modules::merge_extended_declarations(&mut spec, path).expect("modules load");
    let cfg =
        parse_cfg(&fs::read_to_string(path.with_extension("cfg")).unwrap()).expect("cfg parses");
    let mut config = CheckerConfig {
        liveness_engine: tla_checker::checker::LivenessEngine::Legacy,
        spec_path: Some(path.to_path_buf()),
        ..Default::default()
    };
    let Err(message) = apply_config(
        &cfg,
        &mut spec,
        &mut Env::new(),
        &mut config,
        &[],
        &[],
        false,
    ) else {
        panic!("the legacy engine must refuse the fairness it cannot apply");
    };
    assert!(
        message.contains("the legacy liveness engine does not support"),
        "{message}"
    );
}

#[test]
fn test_should_violate_init_part_of_an_instance_spec_with_mapped_fairness() {
    use tla_checker::checker::PropertyViolationKind;
    let path = "test_cases/should_violate/refinement_instance/RefinementInitMappedFairness.tla";
    match check_with_engine(path, tla_checker::checker::LivenessEngine::Tableau) {
        CheckResult::PropertyViolation(violation, _) => {
            assert_eq!(violation.property.as_ref(), "Refinement");
            assert_eq!(violation.kind, PropertyViolationKind::Init);
            assert_eq!(violation.trace.len(), 1);
        }
        other => panic!("TLC reports the initial state violates Refinement, got: {other:?}"),
    }
}

#[test]
fn test_should_error_instance_spec_property_reports_the_module_error() {
    let path = Path::new("test_cases/should_error/refinement_instance/RefinementMissingModule.tla");
    let input = fs::read_to_string(path).unwrap();
    let mut spec = parse(&input).expect("spec parses");
    let cfg =
        parse_cfg(&fs::read_to_string(path.with_extension("cfg")).unwrap()).expect("cfg parses");
    let mut config = CheckerConfig {
        spec_path: Some(path.to_path_buf()),
        ..Default::default()
    };
    let Err(message) = apply_config(
        &cfg,
        &mut spec,
        &mut Env::new(),
        &mut config,
        &[],
        &[],
        false,
    ) else {
        panic!("the instanced module is missing, so A!Spec cannot be expanded");
    };
    assert!(
        message.contains("module NoSuchAbstractModule not found"),
        "{message}"
    );
    let root =
        Path::new("test_cases/should_error/refinement_instance/RootPropertyMissingModule.tla");
    let result = check_spec_file(root);
    assert!(
        matches!(result, CheckResult::Ok(_)),
        "a property that does not use the missing instance is checked as before, got: {result:?}"
    );
}

/// An `ASSUME ... PROVE` nested in the assumptions of a theorem's `ASSUME`, as in
/// the TLAPS modules `NaturalsInduction` and `FiniteSetTheorems`, is skipped with
/// the theorem (#518). SANY accepts the spec and TLC finds 1 distinct state.
#[test]
fn test_should_pass_nested_assume_prove() {
    let path = Path::new("test_cases/should_pass/proofs/nested_assume_prove.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
        other => panic!("expected Ok, got: {other:?}"),
    }
}

/// Theorem and proof syntax is skipped: `PROPOSITION`, nested and doubly nested
/// `ASSUME ... PROVE`, `NEW CONSTANT`/`VARIABLE`/`STATE`/`ACTION`/`TEMPORAL`,
/// every proof step form and `<+>`/`<*>` labels (#518). SANY accepts the spec and
/// TLC finds 3 distinct states.
#[test]
fn test_should_pass_proof_shapes() {
    let path = Path::new("test_cases/should_pass/proofs/proof_shapes.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 3),
        other => panic!("expected Ok, got: {other:?}"),
    }
}

/// A definition that follows a step label is local to the proof, whether on the
/// label's line (`<1> InvStep == ...`, `<1>4. InvAfterObvious == ...` after an
/// `OBVIOUS`) or on the next one (`<1>2.` then `InvNextLine == ...`), so none is
/// auto-detected as an invariant. A step named in a `BY` list, also on its own
/// line (`BY <1>1,` then `<1>3`, or `BY` then `<1>1`), is not a label, so the
/// definition after it (`Flip`, `Next`) stays a module definition (#518). The
/// spec has no cfg, so `TypeOK` is the only invariant detected; TLC with
/// `INVARIANT TypeOK` finds 2 distinct states.
#[test]
fn test_should_pass_proof_step_definition() {
    let path = Path::new("test_cases/should_pass/proofs/proof_step_definition.tla");
    let spec = parse(&fs::read_to_string(path).unwrap()).unwrap();
    let names: Vec<&str> = spec.definitions.keys().map(|name| name.as_ref()).collect();
    for local in ["InvStep", "InvNextLine", "InvAfterObvious"] {
        assert!(!names.contains(&local), "{local} leaked: {names:?}");
    }
    for module in ["Flip", "Next"] {
        assert!(names.contains(&module), "{module} missing: {names:?}");
    }
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 2),
        other => panic!("expected Ok, got: {other:?}"),
    }
}

/// A `LET` in a theorem's assumptions (`ASSUME NEW c \in Nat, LET a == 1 IN ...
/// PROVE TRUE`) does not end the `ASSUME ... PROVE`: its definition is local to
/// it (#518). SANY accepts the spec and TLC finds 1 distinct state.
#[test]
fn test_should_pass_assume_let_definition() {
    let path = Path::new("test_cases/should_pass/proofs/assume_let_definition.tla");
    match check_spec_file(path) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 1),
        other => panic!("expected Ok, got: {other:?}"),
    }
}

/// A module `ASSUME` after a theorem with a nested `ASSUME ... PROVE` is still
/// checked: `N > 5` is FALSE for `N = 2`, as TLC reports (#518).
#[test]
fn test_should_violate_nested_assume_then_assume() {
    let path = Path::new("test_cases/should_violate/proofs/nested_assume_then_assume.tla");
    let result = check_spec_file(path);
    assert!(
        matches!(
            result,
            CheckResult::PrepareError(PrepareSpecError::AssumeViolation(_))
        ),
        "got: {result:?}"
    );
}

fn check_on_both_engines(path: &str) -> [(bool, CheckResult); 2] {
    [false, true].map(|use_inference_engine| {
        let config = CheckerConfig {
            use_inference_engine,
            ..Default::default()
        };
        (use_inference_engine, check_loaded(Path::new(path), config))
    })
}

#[test]
fn test_should_pass_unchanged_builtin_call() {
    for (inference, result) in
        check_on_both_engines("test_cases/should_pass/unchanged_builtin_call.tla")
    {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 4),
            "inference engine: {inference}: TLC finds 4 distinct states, got: {result:?}"
        );
    }
}

#[test]
fn test_should_pass_unchanged_cardinality() {
    for (inference, result) in
        check_on_both_engines("test_cases/should_pass/unchanged_cardinality.tla")
    {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 3),
            "inference engine: {inference}: TLC finds 3 distinct states, got: {result:?}"
        );
    }
}

/// `UNCHANGED vars` in an instanced module with `vars == <<y, z>>` and the
/// instance substituting `y <- f[1] + f[2], z <- c` is
/// `<<f'[1] + f'[2], c'>> = <<f[1] + f[2], c>>` split per component, so it
/// assigns `c'` (#253): also when `vars` is reached through another definition
/// or a nested tuple, from a parameterized instance or through an instance of an
/// instance. A tuple a `LET` name or a `WITH` substitution stands for
/// (`UNCHANGED v` with `v == <<f, s, c, [k |-> c]>>`, `a <- <<f, f[1], <<c>>,
/// [k |-> c]>>`) splits the same way. A record stays compared whole once `c'` is
/// assigned. TLC: no error, 6 distinct states each.
#[test]
fn test_should_pass_unchanged_instanced_definition() {
    for name in [
        "unchanged_instanced_definition",
        "unchanged_instanced_definition_via",
        "unchanged_instanced_definition_nested_tuple",
        "unchanged_instanced_definition_parameterized",
        "unchanged_instanced_definition_nested_instance",
        "unchanged_instanced_definition_record",
        "unchanged_let_tuple",
        "unchanged_substituted_tuple",
    ] {
        let path = format!("test_cases/should_pass/unchanged_instanced_definition/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == 6),
                "{name}, inference engine: {inference}: TLC finds 6 distinct states, got: {result:?}"
            );
        }
    }
}

/// The named instances a parameterized instance's module declares are resolved
/// per `P(args)`, with `P`'s parameters and `WITH` applied to theirs (#254):
/// `P(1)!GetJ`, `P(1)!J!Get`, two and three levels down, with a state-level
/// argument, an unnamed `INSTANCE` and a parameterized `Q(x)` in that module,
/// which a static instance's module may declare too (`N!Q(1)!Get`, #497), a
/// `LET` instance in that module, through variables with priming, `UNCHANGED`
/// and `ENABLED`, and with parameter names shared between the levels. A
/// parameter named like a constant or variable of the instanced module, or of a
/// module instanced inside it, or like a named instance of that module (`J`,
/// `Q`), substitutes only into the `WITH` expressions and the implicit
/// substitution of that name. TLC: no error, 2, 12, 7, 4 and 2 distinct states.
#[test]
fn test_should_pass_parameterized_nested_instance() {
    for (name, states) in [
        ("parameterized_nested_instance", 2),
        ("parameterized_nested_instance_vars", 12),
        ("parameterized_nested_instance_scope", 7),
        ("parameterized_instance_capture", 4),
        ("parameterized_instance_alias_names", 2),
    ] {
        let path = format!("test_cases/should_pass/parameterized_nested_instance/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == states),
                "{name}, inference engine: {inference}: TLC finds {states} distinct states, got: {result:?}"
            );
        }
    }
}

/// An operator argument of a qualified call names the caller's operator, as
/// for an unqualified call (#252): `I!Twice(Inc, 0)` with the caller's `Inc`
/// beside the instance's own, through `P(k)!`, `I!J!`, `P(k)!J!` and a named
/// instance of a module with an unnamed `INSTANCE`; a `LAMBDA`, a caller `LET`
/// operator, an operator parameter passed on, an operator of two parameters, an
/// instance's operator (`I!Twice(K!Inc, 0)`), one reading a state variable, a
/// `LAMBDA` reading a bound name the body binds too, an action applied by the
/// instance (`I!Act(Step)` with `Step(a) == v' = a % 3`), and one in `Init`,
/// under `ENABLED` and in a `WF` that `<>(v = 12)` needs. TLC: no error, 3, 7
/// and 3 distinct states.
#[test]
fn test_should_pass_instance_operator_argument() {
    for (name, states) in [
        ("instance_operator_argument", 3),
        ("instance_operator_argument_action", 7),
        ("instance_operator_argument_liveness", 3),
    ] {
        let path = format!("test_cases/should_pass/instance_operator_argument/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == states),
                "{name}, inference engine: {inference}: TLC finds {states} distinct states, got: {result:?}"
            );
        }
    }
}

/// A value argument of a qualified call is evaluated once, as in TLC, not put in
/// place of its parameter: `I!Thrice(K!Bump)` and `P(1)!Thrice(K!Bump)`, where the
/// instance operator without parameters `K!Bump` counts its evaluations with
/// `TLCSet`, count one each (#252). TLC: no error, 3 distinct states.
#[test]
fn test_should_pass_instance_value_argument_once() {
    let path = "test_cases/should_pass/instance_operator_argument/instance_value_argument_once.tla";
    for (inference, result) in check_on_both_engines(path) {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == 3),
            "inference engine: {inference}: TLC finds 3 distinct states, got: {result:?}"
        );
    }
}

/// An operator with parameters of a parameterized instance passed as an operator
/// argument, `I!Twice(P(3)!Add1, 0)` in an invariant and `I!Act(P(3)!Step)` in
/// `Next`, is an error before the search, as SANY rejects it ("Selector `P' should not have
/// argument(s)"), on both engines (#252).
#[test]
fn test_should_error_instance_parameterized_operator_argument() {
    for name in [
        "instance_parameterized_operator_argument",
        "instance_parameterized_operator_argument_action",
    ] {
        let path =
            format!("test_cases/should_error/instance_parameterized_operator_argument/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            let CheckResult::PrepareError(PrepareSpecError::ModuleParse(error)) = &result else {
                panic!("{name}, inference engine: {inference}: expected an error, got: {result:?}");
            };
            assert!(
                error.contains("P(...)!")
                    && error.contains("cannot be passed as an operator argument"),
                "{name}, inference engine: {inference}: got: {error}"
            );
        }
    }
}

#[test]
fn test_should_pass_unchanged_sum_action_property() {
    for (inference, result) in
        check_on_both_engines("test_cases/should_pass/unchanged_sum_property.tla")
    {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 3),
            "inference engine: {inference}: TLC finds 3 distinct states, got: {result:?}"
        );
    }
}

#[test]
fn test_should_violate_unchanged_sum_action_property() {
    use tla_checker::checker::PropertyViolationKind;
    for (inference, result) in
        check_on_both_engines("test_cases/should_violate/unchanged_sum_property_violated.tla")
    {
        match result {
            CheckResult::PropertyViolation(violation, _) => {
                assert_eq!(
                    violation.property.as_ref(),
                    "Preserved",
                    "inference: {inference}"
                );
                assert_eq!(
                    violation.kind,
                    PropertyViolationKind::Action,
                    "inference: {inference}"
                );
                assert_eq!(violation.trace.len(), 2, "inference: {inference}");
            }
            other => panic!(
                "inference engine: {inference}: TLC reports Preserved violated, got: {other:?}"
            ),
        }
    }
}

#[test]
fn test_should_violate_unchanged_tuple_of_application() {
    for (inference, result) in
        check_on_both_engines("test_cases/should_violate/unchanged_tuple_application.tla")
    {
        match result {
            CheckResult::InvariantViolation(cex, _) => {
                assert_eq!(cex.trace.len(), 3, "inference: {inference}")
            }
            other => {
                panic!("inference engine: {inference}: TLC reports Inv violated, got: {other:?}")
            }
        }
    }
}

#[test]
fn test_should_error_unchanged_expression_leaves_variables_unassigned() {
    let path = Path::new("test_cases/should_error/unchanged_expression_unassigned.tla");
    let result = check_loaded(path, CheckerConfig::default());
    match result {
        CheckResult::NextError(error, ..) => {
            assert!(error.to_string().contains("x'"), "{error}")
        }
        other => panic!("TLC reports x' undefined, got: {other:?}"),
    }
}

fn next_parse_error(input: &str) -> String {
    match parse(input) {
        Ok(spec) => match spec.definitions.get("Next").map(|(_, body)| body.as_ref()) {
            Some(tla_checker::ast::Expr::Unparsed(unparsed)) => unparsed.message.clone(),
            other => panic!("Next must not parse, got: {other:?}"),
        },
        Err(error) => error.message,
    }
}

#[test]
fn test_should_error_unchanged_expression_with_prime() {
    let input = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x /\\ UNCHANGED (x' + 1)\n====\n";
    let error = next_parse_error(input);
    assert!(error.contains("cannot be primed"), "{error}");
}

#[test]
fn test_should_error_unchanged_of_primed_operand_in_any_form() {
    for name in [
        "unchanged_primed_operator_argument",
        "unchanged_primed_index",
        "unchanged_primed_definition_in_tuple",
    ] {
        let path = format!("test_cases/should_error/{name}.tla");
        let input = fs::read_to_string(&path).expect("failed to read spec file");
        let error = next_parse_error(&input);
        assert!(
            error.contains("cannot be primed"),
            "{name}: SANY reports a level error in applying UNCHANGED, got: {error}"
        );
    }
}

#[test]
fn test_should_pass_unchanged_of_suffixed_parentheses_and_tuple() {
    for (inference, result) in
        check_on_both_engines("test_cases/should_pass/unchanged_suffix_after_parentheses.tla")
    {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 3),
            "inference engine: {inference}: TLC finds 3 distinct states, got: {result:?}"
        );
    }
}

#[test]
fn test_should_pass_unchanged_of_let_reducing_to_variable() {
    for (inference, result) in
        check_on_both_engines("test_cases/should_pass/unchanged_let_of_variable.tla")
    {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 3),
            "inference engine: {inference}: TLC finds 3 distinct states, got: {result:?}"
        );
    }
}

#[test]
fn test_should_pass_unchanged_tuple_of_index_and_variable() {
    for (inference, result) in
        check_on_both_engines("test_cases/should_pass/unchanged_tuple_of_index.tla")
    {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 2),
            "inference engine: {inference}: TLC finds 2 distinct states, got: {result:?}"
        );
    }
}

/// TLC checks a new state's invariants as soon as it generates the state, before
/// it generates the next one, so an invariant reading `TLCGet` sees the
/// `TLCSet` of the action that produced the state and not of a later successor,
/// with a `CONSTRAINT`, a `VIEW` and a `SYMMETRY` too, and a `TLCSet` in an invariant is seen
/// by the successors generated after it (#287). TLC passes each with these
/// distinct state counts.
#[test]
fn test_should_pass_invariants_checked_as_states_are_generated() {
    for (name, distinct) in [
        ("invariant_sees_tlcset_as_generated", 3),
        ("invariant_sees_tlcset_as_generated_constraint", 3),
        ("invariant_sees_tlcset_as_generated_view", 3),
        ("invariant_sees_tlcset_as_generated_symmetry", 2),
        ("invariant_tlcset_seen_by_next", 5),
    ] {
        for (inference, result) in
            check_on_both_engines(&format!("test_cases/should_pass/{name}.tla"))
        {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == distinct),
                "{name}, inference engine: {inference}: TLC finds {distinct} distinct states, \
                 got: {result:?}"
            );
        }
    }
}

/// TLC checks a successor outside the `CONSTRAINT` every time it is generated:
/// the second, duplicate `x = 1` is generated third, so `TLCGet("generated") < 3`
/// is violated there and generation stops, with 3 states generated and the last
/// step taken by `Up` (#287). Asserted under the walker engine.
#[test]
fn test_should_violate_excluded_duplicate_checked_each_time() {
    if inference_engine_selected() {
        return;
    }
    let result = check_spec_file(Path::new(
        "test_cases/should_violate/excluded_duplicate_checked_each_time.tla",
    ));
    assert!(
        matches!(&result, CheckResult::InvariantViolation(cex, stats)
            if stats.states_generated == 3 && cex.actions.last() == Some(&Some(Arc::from("Up")))),
        "TLC reports the violation after 3 generated states, got: {result:?}"
    );
}

/// A `CONSTRAINT` is evaluated once for each successor even when invariants are
/// checked as successors are generated: its `TLCSet` counts 1, 2, 3, so
/// `TLCGet(1) <= 3` first fails on `x = 3`, with a 4-state trace as in TLC (#287).
#[test]
fn test_should_violate_constraint_evaluated_once() {
    for (inference, result) in
        check_on_both_engines("test_cases/should_violate/constraint_evaluated_once.tla")
    {
        assert!(
            matches!(&result, CheckResult::InvariantViolation(cex, _) if cex.trace.len() == 4),
            "inference engine: {inference}: TLC reports a 4-state trace, got: {result:?}"
        );
    }
}

/// A `CONSTRAINT` or `VIEW` error raised while successors are generated and
/// checked ends the run with that error, as in TLC, even when evaluating it again
/// would succeed (its `TLCSet` counter has moved on) (#287).
#[test]
fn test_should_error_constraint_or_view_error_while_generating() {
    let cases = [
        (
            "constraint_error_ends_generation",
            tla_checker::checker::SuccessorCheck::Constraint,
        ),
        (
            "view_error_ends_generation",
            tla_checker::checker::SuccessorCheck::View,
        ),
    ];
    for (name, expected) in cases {
        let path = format!("test_cases/should_error/{name}.tla");
        match check_spec_file(Path::new(&path)) {
            CheckResult::SuccessorError(check, ..) => assert_eq!(check, expected, "{name}"),
            other => panic!("{name}: TLC reports the division by zero, got: {other:?}"),
        }
    }
}

/// Under `--continue`, violations are recorded in the order their states are
/// generated: `InvA` on the repeated `x = 1` outside the `CONSTRAINT`, generated
/// third, before `InvB` on `x = -1`, generated fourth, as TLC `-continue` reports
/// them (#287). Asserted under the walker engine.
#[test]
fn test_continue_reports_violations_in_generation_order() {
    if inference_engine_selected() {
        return;
    }
    let path = Path::new("test_cases/should_violate/continue_reports_in_generation_order.tla");
    let config = CheckerConfig {
        continue_on_violation: true,
        ..Default::default()
    };
    let stats = match check_spec_file_with_config(path, config) {
        CheckResult::Ok(stats) => stats,
        other => panic!("unexpected result: {other:?}"),
    };
    let order: Vec<usize> = stats
        .violation_traces
        .iter()
        .map(|cex| cex.violated_invariant)
        .collect();
    assert_eq!(order, vec![0, 1], "InvA then InvB, as in TLC");
}

/// `TLCGet("queue")` read in `Next` counts the successors already checked and
/// kept, as TLC enqueues each before generating the next: 0, 1 and 2 for the
/// successors of `x = 0` (TLC: no error, 7 states generated) (#287).
#[test]
fn test_should_pass_next_reads_queue_after_checked_state() {
    for (inference, result) in
        check_on_both_engines("test_cases/should_pass/next_reads_queue_after_checked_state.tla")
    {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_generated == 7),
            "inference engine: {inference}: TLC passes with 7 generated, got: {result:?}"
        );
    }
}

/// Priming a `LET` that defines an operator with parameters primes the operator's
/// body, not its parameters, and a call of it primes only its arguments, also when
/// the body reads an outer `LET` name or calls itself (`RECURSIVE`), and a
/// recursive function defined in the `LET` reads itself unprimed; a `RECURSIVE`
/// module operator the `LET` operator calls stays primed next to an inlined call
/// whose own `LET` has its name, also when the module operator is defined after
/// the call (#274). TLC: no error, with 2, 3, 4, 4, 4, 4 and 4 distinct states.
#[test]
fn test_should_pass_primed_let_operator() {
    let cases = [
        ("primed_let_operator", 2),
        ("primed_let_operator_reads_let_name", 3),
        ("primed_let_operator_two_parameters", 4),
        ("primed_let_recursive_operator", 4),
        ("primed_let_recursive_function", 4),
        ("primed_let_operator_calls_module_operator", 4),
        ("primed_let_operator_calls_later_module_operator", 4),
    ];
    for (name, distinct) in cases {
        let path = format!("test_cases/should_pass/primed_let_operator/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == distinct),
                "{name}, inference engine: {inference}: TLC finds {distinct} states, got: {result:?}"
            );
        }
    }
}

/// An `INSTANCE ... WITH` substitution for an infix constant, `CONSTANT _\preceq_`,
/// takes the infix symbol on the left of `<-` and on the right an operator symbol
/// alone (`\leq`, `<`, a user infix operator), an operator name or a `LAMBDA`,
/// also as the last substitution, before `IN` in a `LET` instance (#262). TLC: no error, 1 distinct state each.
#[test]
fn test_should_pass_instance_infix_substitution() {
    let cases = [
        "instance_infix_builtin",
        "instance_infix_lambda",
        "instance_infix_named_operator",
        "instance_infix_last_substitution",
        "instance_infix_user_operator",
        "instance_infix_let",
    ];
    for name in cases {
        let path = format!("test_cases/should_pass/instance_infix_substitution/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == 1),
                "{name}, inference engine: {inference}: TLC finds 1 state, got: {result:?}"
            );
        }
    }
}

/// A primed `LET` whose name or operator parameter an instance operator call
/// reads, `(LET z == x IN I!Eq(z))'`, is evaluated whole in the next state, so
/// the call reads `x'` once, not a second time, also with an `ENABLED` in the
/// instanced operator, a nested `LET`, a `LET` operator and a parameterized
/// instance given the `LET` name as its argument (#279). TLC: no
/// error, 2 distinct states each.
#[test]
fn test_should_pass_primed_let_instance_call() {
    let cases = [
        "primed_let_instance_call",
        "primed_let_instance_enabled",
        "primed_let_instance_nested",
        "primed_let_instance_parameter",
        "primed_let_instance_argument",
    ];
    for name in cases {
        let path = format!("test_cases/should_pass/primed_let_instance/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == 2),
                "{name}, inference engine: {inference}: TLC finds 2 states, got: {result:?}"
            );
        }
    }
}

/// A primed instance operator whose definition is a state variable,
/// `I!Ident'` with `Ident == r` and `r <- x`, is `x'` and assigns it: written in
/// the spec, through an instance substitution `s <- I!Ident` or a parameterized
/// instance argument `P(I!Ident)!Step`, as a membership target with an
/// `UNCHANGED I!Ident` beside it, through a nested instance, through a `LET`
/// body (`LetIdent == LET a == r IN a`), and as a definition an unnamed
/// `INSTANCE` brings in (`Ident' = e`), also with an `EXCEPT` of the primed
/// call's own value (#268). Each name is resolved where it
/// is read: a nested `LET` name is the `LET`'s, not a definition of the same
/// name; an instance operator reads the instance's definitions, an extended
/// module's included, not the root's; and `y' = 2` in `G(z) == y' = 2` is the
/// definition `y == x` primed, also when `G` is called under a quantifier
/// binding `y` in another operator (`Apply(F(_)) == \E y \in {7} : F(1)`). TLC:
/// no error, 4 distinct states each (15 for the membership, 2 for the operator
/// arguments). Both engines: the inference engine takes the primed call as a
/// candidate source of the variable it stands for, as the walker assigns it.
#[test]
fn test_should_pass_primed_instance_call() {
    let cases = [
        ("primed_instance_call", 4),
        ("primed_instance_call_substitution", 4),
        ("primed_instance_call_parameter", 4),
        ("primed_instance_call_membership", 15),
        ("primed_instance_call_nested", 4),
        ("primed_instance_call_let", 4),
        ("primed_instance_call_unnamed", 4),
        ("primed_instance_call_let_nested", 4),
        ("primed_instance_call_let_clash", 4),
        ("primed_instance_call_extended", 4),
        ("primed_instance_call_operator_argument", 2),
        ("primed_instance_call_operator_argument_assign", 2),
        ("primed_instance_call_except", 4),
    ];
    for (name, states) in cases {
        let path = format!("test_cases/should_pass/primed_instance_call/{name}.tla");
        for use_inference_engine in [false, true] {
            let config = CheckerConfig {
                use_inference_engine,
                ..Default::default()
            };
            let result = check_loaded(Path::new(&path), config);
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == states),
                "{name} (inference engine: {use_inference_engine}): TLC finds {states} states, \
                 got: {result:?}"
            );
        }
    }
}

/// `y' = 2` where `\E y \in {1, 2}` binds `y` is no assignment of the variable
/// behind a definition `y == x`, so `x' = 3 - y` decides `x'` and `Inv`
/// (`x # 2`) is never violated. TLC: no error, 4 distinct states (#588).
#[test]
fn test_primed_bound_name_is_no_definition() {
    let result = check_spec_file_allow_deadlock(Path::new(
        "test_cases/should_pass/primed_bound_definition.tla",
    ));
    assert!(
        matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == 4),
        "TLC finds 4 states, never Inv violated; got: {result:?}"
    );
}

/// A refinement mapping `y <- MapSeq(x, LAMBDA m : m + 1)`, whose operator
/// defines a recursive function in a `LET`, is primed once in the instanced
/// `y'`, so the refinement `I!MSpec` holds (TLC: no error, 3 distinct states) and
/// one stepping by 2 is violated on the first step (TLC: 2-state trace) (#279).
#[test]
fn test_primed_let_refinement_mapping() {
    let holds = "test_cases/should_pass/primed_let_refinement/primed_let_refinement.tla";
    for (inference, result) in check_on_both_engines(holds) {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == 3),
            "inference engine: {inference}: TLC finds 3 states, got: {result:?}"
        );
    }
    let broken = "test_cases/should_violate/primed_let_refinement/primed_let_refinement_broken.tla";
    for (inference, result) in check_on_both_engines(broken) {
        assert!(
            matches!(&result, CheckResult::PropertyViolation(violation, _)
                if violation.property.as_ref() == "ISpec" && violation.trace.len() == 2),
            "inference engine: {inference}: TLC reports ISpec violated in 2 states, got: {result:?}"
        );
    }
}

/// `(LET f(a) == a + x IN f(y))' = 2 * x + 1` holds only when `y' = x`, so `Inv`
/// fails on the second step, as in TLC (3-state trace) (#274).
#[test]
fn test_should_violate_primed_let_operator_value() {
    let path = "test_cases/should_violate/primed_let_operator/primed_let_operator_value.tla";
    for (inference, result) in check_on_both_engines(path) {
        assert!(
            matches!(&result, CheckResult::InvariantViolation(cex, _) if cex.trace.len() == 3),
            "inference engine: {inference}: TLC reports a 3-state trace, got: {result:?}"
        );
    }
}

/// `Check(v) == Big(v)'` called as `Check(x)` primes `x` inside the inlined
/// `Big(v)`, whose argument has the name of its parameter: `done' = (x' >= 2)`
/// makes `Inv == ~done` fail at `x = 2`, as in TLC (#274).
#[test]
fn test_should_violate_primed_call_argument_named_like_parameter() {
    let path = "test_cases/should_violate/primed_let_operator/primed_call_argument_named_like_parameter.tla";
    for (inference, result) in check_on_both_engines(path) {
        assert!(
            matches!(&result, CheckResult::InvariantViolation(cex, _) if cex.trace.len() == 3),
            "inference engine: {inference}: TLC reports a 3-state trace, got: {result:?}"
        );
    }
}

/// `\preceq <- \geq` makes `1 \preceq 2` false, so `Inv == I!Ok` is violated, as
/// in TLC (#262).
#[test]
fn test_should_violate_instance_infix_substitution_value() {
    let path = "test_cases/should_violate/instance_infix_substitution/instance_infix_substitution_value.tla";
    for (inference, result) in check_on_both_engines(path) {
        assert!(
            matches!(&result, CheckResult::InvariantViolation(..)),
            "inference engine: {inference}: TLC reports Inv violated, got: {result:?}"
        );
    }
}

/// A state variable reaching what an instance primes through operator
/// parameters and `LET` names is substituted, not bound by value, so the
/// instance primes it: `Act(w) == P(w)!Step` called as `Act(x)`,
/// `LET c == x IN P(c)!Step`, `P(w)!Q(w)!Step`, `P(w)!Keep` as `UNCHANGED`,
/// `ENABLED Act(x)`, an implicit `WITH` (`P(s) == INSTANCE M1`), an instance
/// operator that primes its parameter (`N!Go(w)` with `Go(w) == P(w)!Step`,
/// `I!Inc(w)` with `Inc(a) == a' = a + 1`, #613), a chain of operators
/// (`A(w) == B(w)`, `B(v) == P(v)!Step`) and of `LET` names, and `WF` of such
/// actions explore TLC's states and satisfy TLC's property (#266).
#[test]
fn test_should_pass_instance_through_parameter() {
    let dir = "test_cases/should_pass/instance_through_parameter";
    for (spec, states) in [
        ("parameter_argument", 4),
        ("let_argument", 4),
        ("nested_parameter_argument", 4),
        ("unchanged_parameter_argument", 12),
        ("enabled_parameter_argument", 4),
        ("fair_parameter_argument", 8),
        ("implicit_substitution", 4),
        ("named_instance_operator", 4),
        ("named_instance_operator_parameter", 4),
        ("static_instance_operator", 4),
        ("two_level_parameter", 4),
        ("let_chain_argument", 4),
        ("nested_let_argument", 4),
        ("let_parameter_argument", 4),
        ("nested_let_parameter_argument", 4),
        ("fair_implicit_substitution", 8),
        ("fair_named_instance_operator", 8),
        ("fair_two_level_parameter", 8),
        ("fair_let_parameter_argument", 8),
    ] {
        for (inference, result) in check_on_both_engines(&format!("{dir}/{spec}.tla")) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == states),
                "{spec}, inference engine: {inference}: TLC finds {states} states, got: {result:?}"
            );
        }
    }
}

/// `Act(x + 0)` primes `x + 0`, which reads the unassigned `x'`: TLC fails on
/// the first step (#266).
#[test]
fn test_should_error_instance_expression_argument() {
    let path = "test_cases/should_error/instance_through_parameter/expression_argument.tla";
    for (inference, result) in check_on_both_engines(path) {
        assert!(
            matches!(&result, CheckResult::NextError(error, ..) if error.to_string().contains("x'")),
            "inference engine: {inference}: TLC reports x' undefined, got: {result:?}"
        );
    }
}

/// A named instance of a module that instances another without a name
/// (`INSTANCE MN WITH n <- o`), through one or two such levels or a named
/// instance inside, assigns the variable its substitution primes, also under
/// `ENABLED` and `WF`, as in TLC (#267).
#[test]
fn test_should_pass_instance_of_unnamed_instance() {
    let dir = "test_cases/should_pass/instance_of_unnamed_instance";
    for (spec, states) in [
        ("named_of_unnamed", 12),
        ("two_unnamed_levels", 4),
        ("named_in_named", 12),
        ("fair_named_of_unnamed", 8),
    ] {
        for (inference, result) in check_on_both_engines(&format!("{dir}/{spec}.tla")) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == states),
                "{spec}, inference engine: {inference}: TLC finds {states} states, got: {result:?}"
            );
        }
    }
}

/// A chain of five primed copies, `b' = a' /\ c' = b' /\ ... /\ e' = d'`, is
/// resolved link by link: TLC finds 4 states, and the same chain adding 1 at
/// each link reaches `e = 5`, violating `Inv` on the first step, as in TLC.
#[test]
fn test_five_link_primed_chain() {
    let copy = "test_cases/should_pass/primed_chain/five_link_copy.tla";
    for (inference, result) in check_on_both_engines(copy) {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == 4),
            "inference engine: {inference}: TLC finds 4 states, got: {result:?}"
        );
    }
    let increment = "test_cases/should_violate/primed_chain/five_link_increment.tla";
    for (inference, result) in check_on_both_engines(increment) {
        assert!(
            matches!(&result, CheckResult::InvariantViolation(cex, _) if cex.trace.len() == 2),
            "inference engine: {inference}: TLC reports Inv violated in 2 states, got: {result:?}"
        );
    }
}

/// Disjunctions of `<>P` or of `[]<>P` formulas, also under `\A` and as the negation
/// of a conjunction, hold under both liveness engines, as TLC reports; the legacy
/// engine used to check each disjunct as its own obligation (#259).
#[test]
fn test_should_pass_liveness_disjunction() {
    let path = "test_cases/should_pass/legacy_liveness_disjunction/LivenessDisjunction.tla";
    for engine in BOTH_LIVENESS_ENGINES {
        let result = check_with_engine(path, engine);
        assert!(
            matches!(result, CheckResult::Ok(_)),
            "{engine:?}: TLC finds no error, got: {result:?}"
        );
    }
}

/// `\A x \in {4, 5} : <>(p = 7) \/ <>(p = x)` fails for `x = 5`, as TLC reports,
/// under both liveness engines (#259).
#[test]
fn test_should_violate_liveness_disjunction() {
    let path =
        "test_cases/should_violate/legacy_liveness_disjunction/LivenessDisjunctionViolated.tla";
    for engine in BOTH_LIVENESS_ENGINES {
        let result = check_with_engine(path, engine);
        assert!(
            matches!(&result, CheckResult::LivenessViolation(v, _) if v.property == "QuantifiedOr"),
            "{engine:?}: TLC reports QuantifiedOr violated, got: {result:?}"
        );
    }
}

/// A cfg `F <- G` for a constant declared with parameters (`CONSTANT F(_)`) makes
/// `F` the operator `G` wherever it is called (#336): in the root, in a module the
/// root extends (an action argument `Step(y, y')`), and in an instanced module
/// through an explicit or implicit `WITH`. TLC finds 4, 6, 7 and 7 distinct states.
#[test]
fn test_should_pass_constant_operator_substitution() {
    for (name, states) in [
        ("constant_operator_substitution", 4),
        ("constant_operator_substitution_extends", 6),
        ("constant_operator_substitution_with", 7),
        ("constant_operator_substitution_instance", 7),
    ] {
        let path = format!("test_cases/should_pass/constant_operator_substitution/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.states_explored == states),
                "{name}.tla, inference engine: {inference}: TLC finds {states} distinct states, got: {result:?}"
            );
        }
    }
}

/// A primed tuple, record or instance tuple, `e' = v`, assigns none of the
/// variables inside `e`: reading their unassigned primed values is an error in
/// the first state, as in TLC, on both engines. `UNCHANGED M!vars` of an
/// instance tuple is `M!vars' = M!vars` and fails the same way in TLC (#257).
#[test]
fn test_should_error_primed_tuple_is_not_an_assignment() {
    for (spec, unassigned) in [
        ("primed_tuple", "undefined variable 'a''"),
        ("primed_singleton_tuple", "undefined variable 'a''"),
        ("primed_record", "undefined variable 'a''"),
        ("primed_tuple_of_itself", "undefined variable 'a''"),
        ("primed_instance_tuple", "x has no next-state value"),
        ("unchanged_instance_tuple", "x has no next-state value"),
    ] {
        let path = format!("test_cases/should_error/primed_tuple/{spec}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            match result {
                CheckResult::NextError(e, trace, ..) => {
                    assert!(
                        e.to_string().contains(unassigned),
                        "{spec} inference={inference}: TLC reports {unassigned}, got: {e}"
                    );
                    assert_eq!(trace.len(), 1, "{spec} inference={inference}");
                }
                other => panic!("{spec} should fail, inference={inference}, got: {other:?}"),
            }
        }
    }
}

/// A constant operator substituted by an operator with a different number of
/// parameters is an error, as in TLC ("The configuration file substitutes for F
/// with G of different number of arguments").
#[test]
fn test_should_error_constant_operator_arity() {
    let path = "test_cases/should_error/constant_operator_arity/constant_operator_arity.tla";
    for (inference, result) in check_on_both_engines(path) {
        assert!(
            matches!(
                &result,
                CheckResult::PrepareError(PrepareSpecError::ConstantSubstitution(message))
                    if message.contains("'G' takes 2 argument(s) and 'F' takes 1")
            ),
            "inference engine: {inference}: expected the argument count mismatch, got: {result:?}"
        );
    }
}

/// A constant operator, `CONSTANT F(_)`, that the cfg does not assign is
/// reported missing, as TLC reports it ("The constant parameter F is not
/// assigned a value by the configuration file"), though a module the spec
/// extends defines a `LOCAL F`, which the spec does not see, under both
/// engines.
#[test]
fn test_should_error_constant_operator_unassigned() {
    let path =
        "test_cases/should_error/constant_operator_unassigned/constant_operator_unassigned.tla";
    for (inference, result) in check_on_both_engines(path) {
        assert!(
            matches!(
                &result,
                CheckResult::PrepareError(PrepareSpecError::MissingConstants(missing))
                    if missing.iter().any(|name| name.as_ref() == "F")
            ),
            "inference engine: {inference}: expected F reported missing, got: {result:?}"
        );
    }
}

/// An argument of an operator used inside `ENABLED` is substituted, so the primed
/// variables it holds are those `ENABLED` binds: `Op(x')` with
/// `Op(a) == ENABLED (a = 1 /\ x' = 0)` is never enabled (TLC: 1 distinct state),
/// also through another operator, and with `ENABLED (x' = 0 /\ a = 0)` always is
/// (TLC: 4 distinct states) (#276). The same holds for an instance operator,
/// `I!En(x')`, and for an operator passed as an argument, `Apply(G, x')` with
/// `Apply(F(_), v) == F(v)`, in `Next` (TLC: 1 distinct state) and in a property
/// that negates such a call inside `ENABLED` (TLC: no violation, 4 distinct states),
/// also when a recursive operator, alone or through another, rotates the primed
/// argument through its parameters before `ENABLED` reads it (TLC: no violation,
/// 4 distinct states).
#[test]
fn test_should_pass_enabled_primed_argument() {
    for (spec, states) in [
        ("enabled_primed_argument", 1),
        ("enabled_primed_argument_nested", 1),
        ("enabled_primed_argument_after_assignment", 4),
        ("enabled_primed_argument_instance", 1),
        ("enabled_primed_argument_parameterized_instance", 1),
        ("enabled_primed_argument_extended", 1),
        ("enabled_primed_argument_operator_argument", 1),
        ("enabled_primed_argument_instance_property", 4),
        ("enabled_primed_argument_operator_argument_property", 4),
        ("enabled_primed_argument_rotating_property", 4),
        ("enabled_primed_argument_mutual_rotating_property", 4),
    ] {
        let path = format!("test_cases/should_pass/enabled_primed_argument/{spec}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            match result {
                CheckResult::Ok(stats) => assert_eq!(
                    stats.distinct_states, states,
                    "{spec} inference={inference}"
                ),
                other => panic!("{spec} should pass, inference={inference}, got: {other:?}"),
            }
        }
    }
}

/// `Op(x')` with `Op(a) == ENABLED (x' = a)` reads `x'` before `ENABLED` assigns
/// it, an error in the first state as in TLC (#276).
#[test]
fn test_should_error_enabled_assigns_primed_argument() {
    let path =
        "test_cases/should_error/enabled_primed_argument/enabled_assigns_primed_argument.tla";
    for (inference, result) in check_on_both_engines(path) {
        match result {
            CheckResult::NextError(e, trace, ..) => {
                assert!(
                    e.to_string().contains("undefined variable 'x''"),
                    "inference={inference}: TLC reports x undefined, got: {e}"
                );
                assert_eq!(trace.len(), 1, "inference={inference}");
            }
            other => panic!("{path} should fail, inference={inference}, got: {other:?}"),
        }
    }
}

/// Every combination of the state search engine (walker, inference) and the
/// liveness engine (tableau, legacy) a fairness fixture is checked under.
fn check_on_every_engine(path: &str) -> Vec<(String, CheckResult)> {
    [false, true]
        .into_iter()
        .flat_map(|use_inference_engine| {
            BOTH_LIVENESS_ENGINES.map(|liveness_engine| {
                let config = CheckerConfig {
                    use_inference_engine,
                    liveness_engine,
                    ..Default::default()
                };
                (
                    format!("inference={use_inference_engine} {liveness_engine:?}"),
                    check_loaded(Path::new(path), config),
                )
            })
        })
        .collect()
}

/// A `LET` definition or an operator argument that fails to evaluate is an error
/// only where the action or invariant reaches it, as in TLC, also when the
/// fairness constraints evaluate the action on a step (#521): `f[x, "Stationary"]`
/// is outside `f`'s domain, but `x = 5` is false first, under `WF`, `SF`,
/// quantified fairness `\A p \in S : WF_x(A(p))`, as the argument of `WF_x(A(...))`
/// and in an invariant. TLC finds 2 distinct states and no error in each. In
/// `ReachedDomainWeak` the action reaches it only inside the values of a function whose
/// `DOMAIN` it takes, which is no error (#660); TLC reports one.
#[test]
fn test_should_pass_fairness_unreached_let() {
    for name in [
        "UnreachedLetWeak",
        "UnreachedLetStrong",
        "UnreachedLetQuantified",
        "UnreachedArgument",
        "UnreachedLetInvariant",
        "ReachedDomainWeak",
    ] {
        let path = format!("test_cases/should_pass/fairness_unreached_let/{name}.tla");
        for (engines, result) in check_on_every_engine(&path) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == 2),
                "{name} {engines}: TLC finds 2 distinct states, got: {result:?}"
            );
        }
    }
}

/// A `LET` definition the fairness action reaches still fails, in the state where
/// it is reached (#521): `WF_x(A)` with `A` guarded by `x = 1` reads
/// `f[1, "Stationary"]`, as in TLC, not `f[0, "Stationary"]` in the state where the
/// guard is false.
#[test]
fn test_should_error_fairness_reached_let() {
    let path = "test_cases/should_error/fairness_unreached_let/ReachedLetWeak.tla";
    for (engines, result) in check_on_every_engine(path) {
        match result {
            CheckResult::LivenessError(error, _) => assert!(
                error
                    .error
                    .to_string()
                    .contains(r#"key <<1, "Stationary">> not in function domain"#),
                "{path} {engines}: TLC applies f to <<1, \"Stationary\">>, got: {}",
                error.error
            ),
            other => panic!("{path} {engines}: TLC reports an error, got: {other:?}"),
        }
    }
}

/// `DOMAIN` of a function constructor or a function definition is the set after its
/// `\in`, also when every value fails (#660): over a finite set, over `Nat` or a filter
/// of it reached in several ways, over a `SUBSET`, of a recursive definition, and when
/// the failure is a deferred `LET` definition only the values read, or a member that a
/// tuple of bound names does not match (`DomainOfTuplePattern`). TLC reports the
/// error of a value where it builds the function, and agrees on the others. A filter
/// over the product that a function of two arguments has as its `DOMAIN` tests only the
/// element asked for (`FilterOverProduct`), as over a product written directly.
/// The predicate of a filter over `DOMAIN f` may use `DOMAIN f` itself, directly or
/// through an operator or another function (`FilterReadingDomain`).
/// A filter over an `IF` is one over the branch taken, a product included, and evaluates
/// the condition once for a test, so conditions that nest such filters do not multiply
/// (`FilterOverBranch`, `FilterOverListedBranches`).
#[test]
fn test_should_pass_domain_without_values() {
    for name in [
        "DomainOfConstructor",
        "DomainOfDefinition",
        "DomainOfDeferred",
        "DomainOfLetPerBinding",
        "DomainOfRecursive",
        "DomainOfTuplePattern",
        "DomainOverFilter",
        "DomainOverNat",
        "DomainOverReachedNat",
        "DomainOverSubset",
        "DomainOverSubstitutedConstant",
        "FilterOverBranch",
        "FilterOverListedBranches",
        "FilterOverProduct",
        "FilterReadingDomain",
    ] {
        let path = format!("test_cases/should_pass/domain_without_values/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == 2),
                "{name} inference={inference}: expected 2 distinct states, got: {result:?}"
            );
        }
    }
}

/// `DOMAIN f` behaves as the set it is: a filter over it raises the error of its
/// predicate at every element of an interval, of the listed branch of an `IF`, also
/// inside another filter, and of an intersection with one listed side, a failing listed
/// domain is an error also when no element is tested against it, and so is a domain or a
/// set that depends on itself, and a failing set that an empty set or function is tested against.
/// TLC reports each.
#[test]
fn test_should_error_domain_without_values() {
    for (name, expected) in [
        ("FilterOverDomain", "division by zero"),
        ("FilterOverBranch", "division by zero"),
        ("FilterOverListedBranch", "division by zero"),
        ("FilterOverFilteredBranch", "division by zero"),
        ("FilterOverIntersection", "division by zero"),
        ("FilterOverItself", "the set `S` depends on itself"),
        ("EmptySubsetOfFilter", "division by zero"),
        ("EmptyFunctionToFilter", "division by zero"),
        ("SubsetOfItself", "the set `S` depends on itself"),
        ("SequenceOverItself", "the set `S` depends on itself"),
        ("FailingDomain", "division by zero"),
        (
            "DomainOfItself",
            "used as a whole value in its own definition",
        ),
        (
            "DomainOfEachOther",
            "used as a whole value in its own definition",
        ),
    ] {
        let path = format!("test_cases/should_error/domain_without_values/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            match result {
                CheckResult::InvariantError(e, ..) => assert!(
                    e.to_string().contains(expected),
                    "{name} inference={inference}: expected `{expected}`, got: {e}"
                ),
                other => panic!("{name} inference={inference}: expected an error, got: {other:?}"),
            }
        }
    }
}

/// A deferred `LET` definition read inside a function constructor raises its own
/// error, as TLC does, not an undefined name (#521).
#[test]
fn test_should_error_deferred_let_in_function_constructor() {
    let path = "test_cases/should_error/fairness_unreached_let/DeferredInConstructor.tla";
    for (inference, result) in check_on_both_engines(path) {
        match result {
            CheckResult::InvariantError(e, ..) => assert!(
                e.to_string()
                    .contains(r#"key <<0, "Stationary">> not in function domain"#),
                "inference={inference}: TLC applies f to <<0, \"Stationary\">>, got: {e}"
            ),
            other => panic!("inference={inference}: TLC reports an error, got: {other:?}"),
        }
    }
}

/// A failing `LET` definition of `Next` that the action never reads (`x = 5` is
/// false first) is no error on either engine, as in TLC (#521): the inference
/// engine collects the candidates of `x'` from the body with the error deferred,
/// where it stopped on the error or left `x'` without candidates. TLC finds 2
/// distinct states.
#[test]
fn test_should_pass_unreached_let_in_next() {
    let path = "test_cases/should_pass/fairness_unreached_let/UnreachedLetInNext.tla";
    for (inference, result) in check_on_both_engines(path) {
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == 2),
            "inference={inference}: TLC finds 2 distinct states, got: {result:?}"
        );
    }
}

/// A module written after the root module's `====` in the same file resolves for
/// `INSTANCE` (named, unnamed, parameterized), `EXTENDS`, a cfg `PROPERTY`,
/// another trailing module and a module of another file, after a file of the
/// same name, whatever text lies between the modules or an earlier module that
/// does not lex, as if each module were in a file of its own (#599): a `====`
/// inside a comment does not end it, a module commented out or nested in another
/// module does not shadow a later top-level one, an indented header or one after
/// a comment on its line opens a module as it would in its own file, a proof's
/// `BY DEF MODULE M` opens none, and prose starting like a header without its
/// closing dashes is not one. The counts are TLC's on the same modules
/// split into files; TLC's extractor on the single file matches lines instead
/// and differs for the nested, commented and indented cases.
#[test]
fn test_should_pass_trailing_modules() {
    for (spec, states) in [
        ("trailing_named_instance", 2),
        ("trailing_unnamed_instance", 3),
        ("trailing_parameterized_instance", 5),
        ("trailing_extends", 4),
        ("trailing_chain", 3),
        ("trailing_file_wins", 6),
        ("trailing_text_between", 3),
        ("trailing_property", 2),
        ("trailing_from_file", 4),
        ("trailing_unterminated_string", 2),
        ("trailing_nested_not_top_level", 2),
        ("trailing_comment_closing", 2),
        ("trailing_commented_between", 2),
        ("trailing_indented_header", 2),
        ("trailing_module_proof", 3),
        ("trailing_root_module_proof", 3),
        ("trailing_root_proof_text_after", 3),
        ("trailing_prose_header", 3),
        ("trailing_comment_before_header", 3),
    ] {
        let path = format!("test_cases/should_pass/trailing_modules/{spec}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            match result {
                CheckResult::Ok(stats) => assert_eq!(
                    stats.distinct_states, states,
                    "{spec} inference={inference}: TLC finds {states} distinct states"
                ),
                other => panic!("{spec} should pass, inference={inference}, got: {other:?}"),
            }
        }
    }
}

/// A line after the root module that starts like a header but has no dashes
/// after the name, `---- MODULE A`, does not open a module, as SANY's grammar
/// requires them: `EXTENDS A` is not found, as in TLC (#599).
#[test]
fn test_should_error_trailing_module_header_without_dashes() {
    let path = "test_cases/should_error/trailing_modules/trailing_header_no_dashes.tla";
    for (inference, result) in check_on_both_engines(path) {
        let message = format!("{result:?}");
        assert!(
            message.contains("module A not found"),
            "inference engine: {inference}: expected A not found, got: {message}"
        );
    }
}

/// A parse error in a module written after the root module is an error, as in
/// TLC, reported at its line in the root's file, where TLC gives the line in the
/// module (#599).
#[test]
fn test_should_error_trailing_module_parse_error() {
    let path = "test_cases/should_error/trailing_modules/trailing_parse_error.tla";
    for (inference, result) in check_on_both_engines(path) {
        let message = format!("{result:?}");
        assert!(
            message.contains("trailing_parse_error.tla/Broken.tla:10:"),
            "inference engine: {inference}: expected the parse error at line 10, got: {message}"
        );
    }
}

/// A module written only inside a comment is not found: `INSTANCE Lib` fails
/// as with no file `Lib.tla`. TLA+ does not define modules after the root, and
/// tla-rs chose to ignore headers in comments, where TLC loads the commented-out
/// text (open discussion in tlaplus/tlaplus#1104) (#599).
#[test]
fn test_should_error_trailing_module_commented_out() {
    let path = "test_cases/should_error/trailing_modules/trailing_commented_out.tla";
    for (inference, result) in check_on_both_engines(path) {
        let message = format!("{result:?}");
        assert!(
            message.contains("not found"),
            "inference engine: {inference}: expected Lib not found, got: {message}"
        );
    }
}

/// An application of a user-defined infix operator is the call it is: its value in the
/// next state (#728), the variables its body assigns in `Init`, `Next` and `ENABLED`,
/// also through a parameter (#479), in an action passed as an argument (#482), a `LET`,
/// an instance or a recursive operator, and its fairness. TLC finds these numbers of
/// distinct states. `InfixInitArgument` passes the conjuncts of `Init` as arguments, to
/// named operators too. `InfixLetChain` has 24 operators in a `LET`, each using the one
/// before twice, whose bodies must not be read again at every use, and `InfixLiveChain`
/// 23 such definitions in a temporal property. The parameters in `InfixInitGuard` stand
/// for guards, so nothing is collected from its large `\\E`. `InfixWrapped` and
/// `InfixFairWrapped` prime what the parameter of a named operator or a `LET` name
/// stands for, as `ExtendedStepWrapped` does with the operators of a module it extends.
/// `InfixStepChain` and `ExtendedStepChain` prime it through several such names. In
/// `ExtendedStepDoubling` each of 22 wrappers names the parameter of the one before
/// twice, so what is primed must not be written out in full. `ExtendedStepLarge` primes
/// a sum of 4,096 terms, which must not keep its current value for its size. `InfixStepLong`
/// has 200 wrappers and takes minutes if each is analysed again for every one around it.
/// `ExtendedStepFunction` reads the variable through functions, one of them recursive,
/// that a `LET` or a parameter names, `ExtendedStepLetOperator` through the `LET`
/// operators of an extended module, and `InfixStepShadowed` primes a parameter whose name
/// a function has outside. The variable in `InfixStepVariable` is all that an extended
/// module declares. In `ExtendedStepCapture` and `InfixStepCapture` the operators that
/// prime an argument bind names that the argument reads through `LET` operators and
/// functions, in every kind of binder, and none may take the place of the caller's.
/// `InfixStepOperand` does the same with an argument that is not primed, and in
/// `InfixStepMutual` the argument is a call of mutually recursive `LET` operators.
/// `ExtendedStepLetParameter` primes a parameter through a `LET` operator that reads it,
/// and the operators of `StepRepeatedParameter` use theirs often enough to have its values
/// in both states, which `StepUnneededArgument` must not look for: its argument has no value
/// where the operator does not use it. `InfixStepRecursiveFunction` primes an operator that
/// reads a recursive function, which has values in the current state as well. `InfixSameName`
/// has two `LET` operators of one name, of which one primes its parameter. In
/// `InitRecursiveGuard` the guards given to a recursive operator assign nothing. The
/// inference engine overflows its stack on mutually recursive actions, with named
/// operators too, so `InfixMutual` runs on the default engine only.
#[test]
fn test_should_pass_infix_operator_steps() {
    for (name, states) in [
        ("InfixAction", 4),
        ("InfixFair", 3),
        ("InfixGuardPrimed", 4),
        ("InfixInLet", 3),
        ("InfixInit", 2),
        ("InfixInitArgument", 4),
        ("InfixInitGuard", 1),
        ("InfixLetChain", 2),
        ("InfixLetNested", 3),
        ("InfixLiveChain", 3),
        ("InfixInstanced", 3),
        ("InfixMutual", 3),
        ("InfixPrimed", 3),
        ("InfixWrapped", 6),
        ("InfixFairWrapped", 3),
        ("ExtendedStepWrapped", 2),
        ("InitRecursiveGuard", 2),
        ("InfixStepChain", 3),
        ("ExtendedStepChain", 3),
        ("ExtendedStepDoubling", 4),
        ("ExtendedStepFunction", 2),
        ("ExtendedStepLarge", 3),
        ("ExtendedStepLetOperator", 2),
        ("InfixStepLong", 3),
        ("InfixStepShadowed", 4),
        ("InfixStepVariable", 3),
        ("InfixSameName", 3),
        ("ExtendedStepCapture", 12),
        ("InfixStepCapture", 5),
        ("InfixStepOperand", 8),
        ("InfixStepMutual", 2),
        ("ExtendedStepLetParameter", 2),
        ("StepRepeatedParameter", 4),
        ("StepUnneededArgument", 4),
        ("InfixStepRecursiveFunction", 7),
    ] {
        let path = format!("test_cases/should_pass/infix_operator_steps/{name}.tla");
        for use_inference_engine in [false, true] {
            if use_inference_engine && name == "InfixMutual" {
                continue;
            }
            let config = CheckerConfig {
                use_inference_engine,
                allow_deadlock: true,
                check_liveness: name == "InfixLiveChain",
                ..Default::default()
            };
            let result = check_loaded(Path::new(&path), config);
            assert!(
                matches!(&result, CheckResult::Ok(stats) if stats.distinct_states == states),
                "{name} inference={use_inference_engine}: expected {states} distinct states, \
                 got: {result:?}"
            );
        }
    }
}

/// `Never` primes an argument that reads the caller's `q` under a `\A q` of its own, so the
/// property is violated by the first step to 1. It held when the caller's name was taken by
/// that binder.
#[test]
fn test_should_violate_captured_step_property() {
    let path = "test_cases/should_violate/infix_operator_steps/StepCaptureProperty.tla";
    for (inference, result) in check_on_both_engines(path) {
        assert!(
            matches!(&result, CheckResult::PropertyViolation(..)),
            "inference={inference}: expected a violation, got: {result:?}"
        );
    }
}

/// An action whose body starts with a `LET` keeps its name in the trace when the name the
/// `LET` binds is replaced by what it stands for, instead of taking the one of the
/// operator called inside. In `NextLetName` the `LET` is around calls in `Next` itself,
/// which name the steps, on the default engine only. TLC names the same actions.
#[test]
fn test_should_violate_let_action_name() {
    let cases: [(&str, &[&str]); 2] = [
        ("LetActionName", &["Named", "Infix", "Plain"]),
        ("NextLetName", &["Up", "Up"]),
    ];
    for (name, expected) in cases {
        let path = format!("test_cases/should_violate/let_action_name/{name}.tla");
        for (inference, result) in check_on_both_engines(&path) {
            if inference && name == "NextLetName" {
                continue;
            }
            let CheckResult::InvariantViolation(counterexample, _) = &result else {
                panic!("{name} inference={inference}: expected a violation, got: {result:?}");
            };
            let actions: Vec<&str> = counterexample
                .actions
                .iter()
                .flatten()
                .map(|action| action.as_ref())
                .collect();
            assert_eq!(actions, expected, "{name} inference={inference}");
        }
    }
}

/// A `LET` definition without parameters that uses a later operator as an action fails
/// (#705), and the error shows the operator as the module writes it.
#[test]
fn test_should_error_infix_used_before_its_definition() {
    let path = Path::new("test_cases/should_error/infix_operator_steps/InfixForward.tla");
    match check_spec_file(path) {
        CheckResult::NextError(error, ..) => assert!(
            error.to_string().ends_with("undefined custom operator: ++"),
            "got: {error}"
        ),
        other => panic!("expected an error, got: {other:?}"),
    }
}

/// `(0 ** 0)'` under `ENABLED`, whose operator reads a variable that is not assigned
/// yet, is an error as `F(0, 0)'` is and as in TLC, not a verdict (#638).
#[test]
fn test_should_error_infix_primed_unassigned() {
    let path = "test_cases/should_error/infix_operator_steps/InfixPrimedUnassigned.tla";
    for (inference, result) in check_on_both_engines(path) {
        match result {
            CheckResult::InvariantError(error, ..) => assert!(
                error.to_string().contains("(0 ** 0)'"),
                "inference={inference}: expected (0 ** 0)' to fail, got: {error}"
            ),
            other => panic!("inference={inference}: expected an error, got: {other:?}"),
        }
    }
}
