mod ast_utils;
mod bags;
mod candidates;
mod combinatorics;
mod community;
mod compare;
mod constant_expressions;
mod context;
mod core;
mod diagnostics;
mod enumerate;
mod error;
mod except;
mod expansions;
mod global_state;
mod helpers;
mod infinite_sets;
mod init;
mod once;
mod operator_calls;
mod random_constants;
mod recursive;
mod search_reads;
mod set_facts;
mod shape;
mod state;
mod user_notes;
mod walk;

use std::collections::BTreeMap;
use std::sync::Arc;

use crate::ast::{Env, Expr, Value};

pub type Definitions = crate::ast::DefinitionMap;
pub type ResolvedInstances = BTreeMap<Arc<str>, Definitions>;

#[derive(Debug, Clone)]
pub struct ParameterizedInstance {
    pub params: Vec<Arc<str>>,
    pub module_defs: Definitions,
    pub substitutions: Vec<(Arc<str>, Expr)>,
    pub abstraction: Option<crate::substitution::InstanceAbstraction>,
}

pub type ParameterizedInstances = BTreeMap<Arc<str>, Arc<ParameterizedInstance>>;

pub use self::context::eval_with_context;
pub use self::core::eval;
pub use self::user_notes::run_warnings;
pub(crate) use self::user_notes::{note_for_user, reset_user_notes};

/// [`eval`] with comparisons of values of different kinds FALSE instead of TLC's
/// error: for predicates tested against states TLC would never compare them on,
/// such as a scenario step against every successor.
pub(crate) fn eval_on_mismatch_false(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
) -> Result<crate::ast::Value, EvalError> {
    compare::with_on_mismatch(compare::OnMismatch::False, || eval(expr, env, defs))
}
pub use self::diagnostics::explain_invariant_failure;
pub(crate) use self::enumerate::Generated;
pub use self::enumerate::Successors;
pub use self::error::EvalError;
pub use self::global_state::{
    CheckerStats, EnumCaps, EvalContext, RunTime, clear_resolved_instances, enum_caps,
    reset_tlc_state, resolved_abstract_state, resolved_instance_def_names,
    resolved_instance_definitions, set_checker_level, set_enum_caps, set_initial_states,
    set_parameterized_instances, set_random_seed, set_resolved_abstract_states,
    set_resolved_instances, set_varying_instances, update_checker_stats,
};
#[cfg(feature = "profiling")]
pub use self::global_state::{
    ProfilingStats, get_profiling_stats, report_profiling_stats, reset_profiling_stats,
};
pub(crate) use self::init::observed_initial_states;
pub use self::init::{InitialStates, generate_initial_states, init_states};
pub use self::state::{
    generate_next_states, is_action_enabled, make_primed_names, next_states,
    next_states_with_guards, state_to_env,
};
#[cfg(not(target_arch = "wasm32"))]
pub(crate) use self::walk::runs_effect;
pub(crate) use self::walk::{Observed, Observer};

pub(crate) use self::ast_utils::Definition;
#[cfg(not(target_arch = "wasm32"))]
pub(crate) use self::ast_utils::rejected_argument_of_run;
pub(crate) use self::ast_utils::uses_name;
pub(crate) use self::ast_utils::{
    binder_names, called_operator, calls_itself, contains_enabled, contains_free_prime_ref,
    contains_prime_ref, defines_temporal, depends_on_path, evaluation_is_observable, expr_contains,
    expr_references, for_each_part, format_expr_brief, hides_temporal_operator,
    highest_level_inside, holds_prime, instance_reads, is_above_constant_level,
    is_seen_to_read_variables, let_definition, let_instance_reads, mentions, mentions_enabled,
    names_in, names_let_instance, names_of, parameterized_let_op, primes_parameter,
    reaches_temporal, reads_variables, references_state, references_state_through,
    refers_through_definitions, used_names, visit_names, visit_subexpressions,
};
pub(crate) use self::compare::values_equal;
pub(crate) use self::constant_expressions::{
    collection_address, is_known_same, keep_constant_expressions, keep_while_assuming,
    know_expressions, members_with, weak_collection,
};
pub(crate) use self::core::{STACK_GROWTH, STACK_RED_ZONE, held_value, operator_call};
pub(crate) use self::expansions::{Origin, kept_for_run};
pub(crate) use self::global_state::copy_let_instance;
#[cfg(not(target_arch = "wasm32"))]
pub(crate) use self::global_state::definitions_of_instances;
pub(crate) use self::global_state::is_instance_of_run;
pub(crate) use self::global_state::{
    EffectState, after_step_from, at_level, evaluate_trace_at, loaded_instances, loads_tlcext,
    noting_search_reads, registers, set_registers, track_trace, with_state_vars, without_effects,
};
pub(crate) use self::global_state::{
    set_checks_deadlock, set_constants_are_named, spec_mentions_enabled, with_enabled_in_run,
};
pub(crate) use self::helpers::{eval_elements, every_element};
pub(crate) use self::infinite_sets::state_value;
pub(crate) use self::operator_calls::is_simple;
pub(crate) use self::search_reads::{
    GivenInstances, ReadRegisters, StateReads, Use, calls_instance, first_used, free_names,
    free_uses, is_changing, is_random_constant, reads_search_data, state_reads,
    uses_run_dependent_builtin, uses_search_data, varies_in_search, varies_itself_within_step,
    varies_within_step,
};
pub(crate) use self::state::{angle_action_enabled_in, bind_state, observed_next_states};
pub use self::walk::{EngineOverride, set_allow_unassigned_stutter, set_use_inference_engine};

/// The value of `domain`, the set a quantifier around a temporal formula ranges over,
/// which is the same throughout a behavior: it is evaluated with the constants only, so
/// one that reads one of `vars` or the run is an error.
pub(crate) fn eval_constant_domain(
    domain: &Expr,
    vars: &[Arc<str>],
    constants: &Env,
    defs: &Definitions,
) -> std::result::Result<Value, EvalError> {
    let depends_on = |what: &str| {
        EvalError::domain_error(format!(
            "the set `{}` a quantifier around a temporal formula ranges over must be constant, \
             and it depends on {what}",
            format_expr_brief(domain)
        ))
    };
    if uses_run_dependent_builtin(domain, defs) {
        return Err(depends_on("the run"));
    }
    eval(domain, &mut constants.clone(), defs).map_err(|error| match error {
        EvalError::UndefinedVar { name, .. }
            if vars.iter().any(|var| **var == *name.trim_end_matches('\'')) =>
        {
            depends_on(&format!("the state variable `{name}`"))
        }
        error => error,
    })
}

/// `defs` with the definitions of the instance `alias` under their
/// [`instance_key`](crate::ast::instance_key)s, by which they refer to each
/// other, as its operators are evaluated: a name of `defs`, which a `WITH`
/// expression or an argument substituted into them refers to, keeps its
/// definition.
pub(crate) fn with_instance_definitions(
    defs: &Definitions,
    alias: &str,
    instance_defs: &Definitions,
) -> Definitions {
    #[cfg(test)]
    crate::work::count(crate::work::Work::Scope);
    let prefix = crate::ast::instance_key(alias, "");
    let mut merged = defs.clone();
    for (name, def) in instance_defs
        .range::<str, _>((
            std::ops::Bound::Included(&*prefix),
            std::ops::Bound::Unbounded,
        ))
        .take_while(|(name, _)| name.starts_with(&*prefix))
    {
        merged.insert(name.clone(), def.clone());
    }
    merged
}

/// The arguments of a parameterized instance `P(args)` as they are substituted
/// for its parameters: an argument that reads no state variable by its value,
/// and any other as the expression itself, so `P(s)!Step` primes `s` and
/// `UNCHANGED` of the parameter leaves `s` unchanged. Without `vars`, every
/// argument is substituted as an expression.
pub(crate) fn instance_arguments(
    args: &[Expr],
    env: &mut Env,
    defs: &Definitions,
    vars: Option<&[Arc<str>]>,
) -> Vec<Expr> {
    args.iter()
        .map(|arg| match vars {
            Some(vars) if !ast_utils::references_state(arg, vars, defs) => {
                eval(arg, env, defs).map_or_else(|_| arg.clone(), Expr::Lit)
            }
            _ => arg.clone(),
        })
        .collect()
}

pub(crate) fn resolve_parameterized_defs_symbolic(
    param_inst: &ParameterizedInstance,
    inst_arg_exprs: Vec<Expr>,
) -> Definitions {
    use crate::substitution::{apply_instance_substitutions, apply_substitutions, with_arguments};

    let param_subs: Vec<(Arc<str>, Expr)> = param_inst
        .params
        .iter()
        .cloned()
        .zip(inst_arg_exprs)
        .collect();

    let substituted_subs: Vec<(Arc<str>, Expr)> = param_inst
        .substitutions
        .iter()
        .map(|(name, expr)| (name.clone(), with_arguments(expr, &param_subs)))
        .collect();

    let mut all_subs = param_subs;
    all_subs.extend(substituted_subs);
    apply_instance_substitutions(
        &param_inst.module_defs,
        &all_subs,
        param_inst.abstraction.as_ref(),
        apply_substitutions,
    )
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};
    use std::sync::Arc;

    use crate::ast::{Env, Expr, IntDomain, State, Value};

    use super::*;

    fn var(name: &str) -> Arc<str> {
        Arc::from(name)
    }

    #[test]
    fn string_is_decided_by_membership_and_not_enumerated() {
        let mut env = Env::new();
        crate::stdlib::load_builtins(&mut env);
        let defs = Definitions::new();
        let member = |value: Value, env: &mut Env| {
            eval(
                &Expr::In(
                    Box::new(Expr::Lit(value)),
                    Box::new(Expr::Var(var("STRING"))),
                ),
                env,
                &defs,
            )
        };
        assert_eq!(
            member(Value::Str("a".into()), &mut env).unwrap(),
            Value::Bool(true)
        );
        let not_a_string = member(Value::Int(3), &mut env).unwrap_err().to_string();
        assert_eq!(
            not_a_string,
            "Attempted to check if the value: 3 is an element of STRING."
        );
        assert_eq!(
            member(Value::Model("m".into()), &mut env).unwrap(),
            Value::Bool(false)
        );
        let every = Expr::Forall(
            var("s"),
            Box::new(Expr::Var(var("STRING"))),
            Box::new(Expr::Lit(Value::Bool(true))),
        );
        let error = eval(&every, &mut env, &defs).unwrap_err().to_string();
        assert!(error.contains("STRING"), "{error}");
    }

    #[test]
    fn a_record_key_that_is_not_an_identifier_is_printed_escaped() {
        let record = Value::Record(Arc::new(
            [(Arc::from("a\"b"), Value::Int(1))].into_iter().collect(),
        ));
        assert_eq!(crate::checker::format_value(&record), r#"("a\"b" :> 1)"#);
    }

    #[test]
    fn quoted_strings_escape_what_a_literal_cannot_hold() {
        assert_eq!(crate::ast::quote_string("a\"b\\c\nd"), r#""a\"b\\c\nd""#);
    }

    #[test]
    fn unchanged_splits_nested_tuple_definitions() {
        use self::core::UnchangedPart::{Expression, Variable};
        let tuple =
            |names: &[&str]| Expr::TupleLit(names.iter().map(|n| Expr::Var(var(n))).collect());
        let definition = |body: Expr| (vec![], Arc::new(body));
        let sum = Expr::Add(Box::new(Expr::Var(var("x"))), Box::new(Expr::Var(var("y"))));
        let record = Expr::RecordLit(vec![(var("a"), Expr::Var(var("x")))]);
        let defs: Definitions = [
            (var("vars"), definition(tuple(&["x", "y"]))),
            (var("tvars"), definition(tuple(&["vars", "l"]))),
            (var("alias"), definition(Expr::Var(var("y")))),
            (
                var("deep"),
                definition(Expr::TupleLit(vec![
                    tuple(&["x"]),
                    tuple(&["alias", "tvars"]),
                ])),
            ),
            (var("loop"), definition(Expr::Var(var("loop")))),
            (var("sum"), definition(sum.clone())),
            (var("rec"), definition(record)),
            (
                var("mixed"),
                definition(Expr::TupleLit(vec![sum.clone(), tuple(&["rec", "l"])])),
            ),
        ]
        .into_iter()
        .collect();
        let parts = |names: &[&str]| {
            core::unchanged_parts(&names.iter().map(|n| var(n)).collect::<Vec<_>>(), &defs)
        };
        let variables = |names: &[&str]| -> Vec<core::UnchangedPart> {
            names.iter().map(|n| Variable(var(n))).collect()
        };
        assert_eq!(parts(&["tvars"]), variables(&["x", "y", "l"]));
        assert_eq!(parts(&["deep"]), variables(&["x", "y", "l"]));
        assert_eq!(parts(&["vars", "x"]), variables(&["x", "y"]));
        assert_eq!(parts(&["loop"]), [Expression(Expr::Var(var("loop")))]);
        assert_eq!(parts(&["sum"]), [Expression(Expr::Var(var("sum")))]);
        assert_eq!(parts(&["rec"]), [Expression(Expr::Var(var("rec")))]);
        assert_eq!(
            parts(&["mixed"]),
            [
                Expression(sum),
                Expression(Expr::Var(var("rec"))),
                Variable(var("l"))
            ]
        );
        assert_eq!(
            core::expand_unchanged_vars(&[var("mixed"), var("tvars")], &defs),
            [var("l"), var("x"), var("y")]
        );
    }

    #[test]
    fn engine_override_restores_previous_selection_on_drop() {
        let before = super::walk::walk_enabled();
        {
            let _override = EngineOverride::new(true, false);
            assert!(
                !super::walk::walk_enabled(),
                "an EngineOverride selecting inference must deselect the walker while held"
            );
        }
        assert_eq!(
            super::walk::walk_enabled(),
            before,
            "the previous engine selection must be restored when the override drops"
        );
    }

    fn lit_int(n: i64) -> Expr {
        Expr::Lit(Value::Int(n))
    }

    fn lit_bool(b: bool) -> Expr {
        Expr::Lit(Value::Bool(b))
    }

    fn var_expr(name: &str) -> Expr {
        Expr::Var(var(name))
    }

    fn prime_expr(name: &str) -> Expr {
        Expr::Prime(var(name))
    }

    fn eq(l: Expr, r: Expr) -> Expr {
        Expr::Eq(Box::new(l), Box::new(r))
    }

    fn and(l: Expr, r: Expr) -> Expr {
        Expr::And(Box::new(l), Box::new(r))
    }

    fn or(l: Expr, r: Expr) -> Expr {
        Expr::Or(Box::new(l), Box::new(r))
    }

    fn add(l: Expr, r: Expr) -> Expr {
        Expr::Add(Box::new(l), Box::new(r))
    }

    fn in_set(elem: Expr, set: Expr) -> Expr {
        Expr::In(Box::new(elem), Box::new(set))
    }

    fn set_range(lo: Expr, hi: Expr) -> Expr {
        Expr::SetRange(Box::new(lo), Box::new(hi))
    }

    fn set_enum(elems: Vec<Expr>) -> Expr {
        Expr::SetEnum(elems)
    }

    fn cartesian(sets: Vec<Expr>) -> Expr {
        Expr::Cartesian(sets)
    }

    fn tuple_lit(elems: Vec<Expr>) -> Expr {
        Expr::TupleLit(elems)
    }

    fn defs() -> Definitions {
        BTreeMap::new()
    }

    #[test]
    fn cartesian_three_way_yields_flat_triples() {
        let d = defs();
        let mut env = Env::new();
        let expr = cartesian(vec![
            set_enum(vec![lit_int(1)]),
            set_enum(vec![lit_int(2)]),
            set_enum(vec![lit_int(3)]),
        ]);
        let result = eval(&expr, &mut env, &d).unwrap();
        let expected = Value::set(
            [Value::tuple(vec![
                Value::Int(1),
                Value::Int(2),
                Value::Int(3),
            ])]
            .into_iter()
            .collect(),
        );
        assert_eq!(result, expected);
    }

    #[test]
    fn cartesian_flat_triple_is_a_member() {
        let d = defs();
        let mut env = Env::new();
        let set = cartesian(vec![
            set_enum(vec![lit_int(1)]),
            set_enum(vec![lit_int(2)]),
            set_enum(vec![lit_int(3)]),
        ]);
        let member = in_set(tuple_lit(vec![lit_int(1), lit_int(2), lit_int(3)]), set);
        assert_eq!(eval(&member, &mut env, &d).unwrap(), Value::Bool(true));
    }

    #[test]
    fn cartesian_right_paren_stays_nested() {
        let d = defs();
        let mut env = Env::new();
        let expr = cartesian(vec![
            set_enum(vec![lit_int(1)]),
            cartesian(vec![set_enum(vec![lit_int(2)]), set_enum(vec![lit_int(3)])]),
        ]);
        let result = eval(&expr, &mut env, &d).unwrap();
        let expected = Value::set(
            [Value::tuple(vec![
                Value::Int(1),
                Value::tuple(vec![Value::Int(2), Value::Int(3)]),
            ])]
            .into_iter()
            .collect(),
        );
        assert_eq!(result, expected);
    }

    #[test]
    fn cartesian_left_paren_stays_nested() {
        let d = defs();
        let mut env = Env::new();
        let expr = cartesian(vec![
            cartesian(vec![set_enum(vec![lit_int(1)]), set_enum(vec![lit_int(2)])]),
            set_enum(vec![lit_int(3)]),
        ]);
        let result = eval(&expr, &mut env, &d).unwrap();
        let expected = Value::set(
            [Value::tuple(vec![
                Value::tuple(vec![Value::Int(1), Value::Int(2)]),
                Value::Int(3),
            ])]
            .into_iter()
            .collect(),
        );
        assert_eq!(result, expected);
    }

    #[test]
    fn cartesian_two_way_unchanged() {
        let d = defs();
        let mut env = Env::new();
        let expr = cartesian(vec![set_enum(vec![lit_int(1)]), set_enum(vec![lit_int(2)])]);
        let result = eval(&expr, &mut env, &d).unwrap();
        let expected = Value::set(
            [Value::tuple(vec![Value::Int(1), Value::Int(2)])]
                .into_iter()
                .collect(),
        );
        assert_eq!(result, expected);
    }

    #[test]
    fn eval_bool_true() {
        let d = defs();
        let mut env = Env::new();
        let result = eval(&lit_bool(true), &mut env, &d).unwrap();
        assert_eq!(result, Value::Bool(true));
    }

    #[test]
    fn eval_bool_false() {
        let d = defs();
        let mut env = Env::new();
        let result = eval(&lit_bool(false), &mut env, &d).unwrap();
        assert_eq!(result, Value::Bool(false));
    }

    #[test]
    fn eval_int_literal() {
        let d = defs();
        let mut env = Env::new();
        let result = eval(&lit_int(42), &mut env, &d).unwrap();
        assert_eq!(result, Value::Int(42));
    }

    #[test]
    fn eval_addition() {
        let d = defs();
        let mut env = Env::new();
        let result = eval(&add(lit_int(3), lit_int(4)), &mut env, &d).unwrap();
        assert_eq!(result, Value::Int(7));
    }

    fn div(l: Expr, r: Expr) -> Expr {
        Expr::Div(Box::new(l), Box::new(r))
    }

    fn modulo(l: Expr, r: Expr) -> Expr {
        Expr::Mod(Box::new(l), Box::new(r))
    }

    #[test]
    fn eval_floored_div_and_mod() {
        let d = defs();
        let mut env = Env::new();
        let cases = [
            (div(lit_int(-7), lit_int(2)), -4),
            (modulo(lit_int(-7), lit_int(2)), 1),
            (div(lit_int(7), lit_int(-2)), -4),
            (div(lit_int(7), lit_int(2)), 3),
            (modulo(lit_int(7), lit_int(2)), 1),
        ];
        for (expr, expected) in cases {
            assert_eq!(eval(&expr, &mut env, &d).unwrap(), Value::Int(expected));
        }
        assert!(eval(&modulo(lit_int(7), lit_int(-2)), &mut env, &d).is_err());
    }

    #[test]
    fn eval_division_by_zero_errors() {
        let d = defs();
        let mut env = Env::new();
        assert!(eval(&div(lit_int(1), lit_int(0)), &mut env, &d).is_err());
        assert!(eval(&modulo(lit_int(1), lit_int(0)), &mut env, &d).is_err());
    }

    fn symbolic_int_env() -> Env {
        let mut env = Env::new();
        env.insert(var("Nat"), Value::IntSet(IntDomain::Nat));
        env.insert(var("Int"), Value::IntSet(IntDomain::Int));
        env
    }

    #[test]
    fn symbolic_int_membership() {
        let d = defs();
        let mut env = symbolic_int_env();
        let cases = [
            (in_set(lit_int(5), var_expr("Nat")), true),
            (in_set(lit_int(-3), var_expr("Nat")), false),
            (in_set(lit_int(-3), var_expr("Int")), true),
            (in_set(lit_int(150), var_expr("Nat")), true),
            (in_set(lit_int(-150), var_expr("Int")), true),
            (
                in_set(
                    lit_int(4),
                    Expr::SetMinus(
                        Box::new(var_expr("Nat")),
                        Box::new(set_enum(vec![lit_int(0)])),
                    ),
                ),
                true,
            ),
            (
                in_set(
                    lit_int(0),
                    Expr::SetMinus(
                        Box::new(var_expr("Nat")),
                        Box::new(set_enum(vec![lit_int(0)])),
                    ),
                ),
                false,
            ),
            (
                in_set(
                    lit_int(-1),
                    Expr::Union(
                        Box::new(var_expr("Nat")),
                        Box::new(set_enum(vec![lit_int(-1)])),
                    ),
                ),
                true,
            ),
        ];
        for (expr, expected) in cases {
            assert_eq!(eval(&expr, &mut env, &d).unwrap(), Value::Bool(expected));
        }
    }

    #[test]
    fn symbolic_int_is_finite_set_false() {
        let d = defs();
        let mut env = symbolic_int_env();
        let nat = Expr::IsFiniteSet(Box::new(var_expr("Nat")));
        let int = Expr::IsFiniteSet(Box::new(var_expr("Int")));
        assert_eq!(eval(&nat, &mut env, &d).unwrap(), Value::Bool(false));
        assert_eq!(eval(&int, &mut env, &d).unwrap(), Value::Bool(false));
    }

    #[test]
    fn symbolic_int_enumeration_errors() {
        let d = defs();
        let mut env = symbolic_int_env();
        let enumerating = [
            Expr::Cardinality(Box::new(var_expr("Nat"))),
            Expr::Forall(
                var("n"),
                Box::new(var_expr("Nat")),
                Box::new(lit_bool(true)),
            ),
            Expr::Forall(
                var("s"),
                Box::new(Expr::Powerset(Box::new(var_expr("Nat")))),
                Box::new(lit_bool(true)),
            ),
        ];
        for expr in enumerating {
            assert!(eval(&expr, &mut env, &d).is_err());
        }
    }

    #[test]
    fn eval_enum_caps_configurable() {
        let d = defs();
        let mut env = Env::new();
        let four = Expr::Forall(
            var("s"),
            Box::new(Expr::Powerset(Box::new(set_range(lit_int(1), lit_int(4))))),
            Box::new(lit_bool(true)),
        );
        set_enum_caps(EnumCaps {
            powerset: 3,
            ..EnumCaps::default()
        });
        assert!(
            eval(&four, &mut env, &d).is_err(),
            "cap 3 must reject listing the subsets of 4 elements"
        );
        set_enum_caps(EnumCaps {
            powerset: 4,
            ..EnumCaps::default()
        });
        assert!(
            eval(&four, &mut env, &d).is_ok(),
            "cap 4 must allow listing the subsets of 4 elements"
        );
        set_enum_caps(EnumCaps::default());
    }

    #[test]
    fn eval_arithmetic_overflow_errors() {
        let d = defs();
        let mut env = Env::new();
        let overflowing = [
            add(lit_int(i64::MAX), lit_int(1)),
            Expr::Mul(Box::new(lit_int(i64::MAX)), Box::new(lit_int(2))),
            Expr::Exp(Box::new(lit_int(2)), Box::new(lit_int(100))),
            Expr::Neg(Box::new(lit_int(i64::MIN))),
            div(lit_int(i64::MIN), lit_int(-1)),
        ];
        for expr in overflowing {
            assert!(eval(&expr, &mut env, &d).is_err());
        }
    }

    #[test]
    fn eval_variable_lookup() {
        let d = defs();
        let mut env = Env::new();
        env.insert(var("x"), Value::Int(10));
        let result = eval(&var_expr("x"), &mut env, &d).unwrap();
        assert_eq!(result, Value::Int(10));
    }

    #[test]
    fn eval_undefined_variable() {
        let d = defs();
        let mut env = Env::new();
        let result = eval(&var_expr("unknown"), &mut env, &d);
        assert!(result.is_err());
    }

    #[test]
    fn eval_set_enum() {
        let d = defs();
        let mut env = Env::new();
        let result = eval(
            &set_enum(vec![lit_int(1), lit_int(2), lit_int(3)]),
            &mut env,
            &d,
        )
        .unwrap();
        let expected: BTreeSet<Value> = [Value::Int(1), Value::Int(2), Value::Int(3)].into();
        assert_eq!(result, Value::set(expected));
    }

    #[test]
    fn eval_set_range() {
        let d = defs();
        let mut env = Env::new();
        let result = eval(&set_range(lit_int(1), lit_int(3)), &mut env, &d).unwrap();
        let expected: BTreeSet<Value> = [Value::Int(1), Value::Int(2), Value::Int(3)].into();
        assert_eq!(result, Value::set(expected));
    }

    #[test]
    fn eval_in_set() {
        let d = defs();
        let mut env = Env::new();
        let result = eval(
            &in_set(
                lit_int(2),
                set_enum(vec![lit_int(1), lit_int(2), lit_int(3)]),
            ),
            &mut env,
            &d,
        )
        .unwrap();
        assert_eq!(result, Value::Bool(true));
    }

    #[test]
    fn eval_not_in_set() {
        let d = defs();
        let mut env = Env::new();
        let result = eval(
            &in_set(lit_int(5), set_enum(vec![lit_int(1), lit_int(2)])),
            &mut env,
            &d,
        )
        .unwrap();
        assert_eq!(result, Value::Bool(false));
    }

    #[test]
    fn eval_in_int_range() {
        let d = defs();
        let mut env = Env::new();
        let result = eval(
            &in_set(lit_int(2), set_range(lit_int(1), lit_int(5))),
            &mut env,
            &d,
        )
        .unwrap();
        assert_eq!(result, Value::Bool(true));
    }

    #[test]
    fn eval_equality() {
        let d = defs();
        let mut env = Env::new();
        assert_eq!(
            eval(&eq(lit_int(1), lit_int(1)), &mut env, &d).unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            eval(&eq(lit_int(1), lit_int(2)), &mut env, &d).unwrap(),
            Value::Bool(false)
        );
    }

    #[test]
    fn eval_conjunction() {
        let d = defs();
        let mut env = Env::new();
        assert_eq!(
            eval(&and(lit_bool(true), lit_bool(true)), &mut env, &d).unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            eval(&and(lit_bool(true), lit_bool(false)), &mut env, &d).unwrap(),
            Value::Bool(false)
        );
    }

    #[test]
    fn eval_disjunction() {
        let d = defs();
        let mut env = Env::new();
        assert_eq!(
            eval(&or(lit_bool(false), lit_bool(true)), &mut env, &d).unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            eval(&or(lit_bool(false), lit_bool(false)), &mut env, &d).unwrap(),
            Value::Bool(false)
        );
    }

    #[test]
    fn init_states_simple() {
        let d = defs();
        let env = Env::new();
        let vars = vec![var("x")];
        let init = eq(var_expr("x"), lit_int(0));
        let states = init_states(&init, &vars, &env, &d).unwrap();
        assert_eq!(states.len(), 1);
        assert_eq!(states[0].values, vec![Value::Int(0)]);
    }

    #[test]
    fn init_states_multiple() {
        let d = defs();
        let env = Env::new();
        let vars = vec![var("x")];
        let init = in_set(var_expr("x"), set_enum(vec![lit_int(1), lit_int(2)]));
        let states = init_states(&init, &vars, &env, &d).unwrap();
        assert_eq!(states.len(), 2);
    }

    #[test]
    fn next_states_counter() {
        let d = defs();
        let mut env = Env::new();
        let vars = vec![var("count")];
        let primed = make_primed_names(&vars);
        let current = State {
            values: vec![Value::Int(0)],
        };
        let next_expr = and(
            in_set(var_expr("count"), set_range(lit_int(0), lit_int(2))),
            eq(prime_expr("count"), add(var_expr("count"), lit_int(1))),
        );
        let successors = next_states(&next_expr, &current, &vars, &primed, &mut env, &d).unwrap();
        assert_eq!(successors.len(), 1);
        assert_eq!(successors[0].state.values, vec![Value::Int(1)]);
    }

    #[test]
    fn next_states_deadlock() {
        let d = defs();
        let mut env = Env::new();
        let vars = vec![var("count")];
        let primed = make_primed_names(&vars);
        let current = State {
            values: vec![Value::Int(3)],
        };
        let next_expr = and(
            in_set(var_expr("count"), set_range(lit_int(0), lit_int(2))),
            eq(prime_expr("count"), add(var_expr("count"), lit_int(1))),
        );
        let successors = next_states(&next_expr, &current, &vars, &primed, &mut env, &d).unwrap();
        assert_eq!(successors.len(), 0);
    }

    #[test]
    fn make_primed_names_correct() {
        let vars = vec![var("x"), var("y")];
        let primed = make_primed_names(&vars);
        assert_eq!(primed.len(), 2);
        assert_eq!(primed[0].as_ref(), "x'");
        assert_eq!(primed[1].as_ref(), "y'");
    }

    #[test]
    fn eval_if_then_else() {
        let d = defs();
        let mut env = Env::new();
        let expr = Expr::If(
            Box::new(lit_bool(true)),
            Box::new(lit_int(1)),
            Box::new(lit_int(2)),
        );
        assert_eq!(eval(&expr, &mut env, &d).unwrap(), Value::Int(1));

        let expr2 = Expr::If(
            Box::new(lit_bool(false)),
            Box::new(lit_int(1)),
            Box::new(lit_int(2)),
        );
        assert_eq!(eval(&expr2, &mut env, &d).unwrap(), Value::Int(2));
    }

    #[test]
    fn eval_let_binding() {
        let d = defs();
        let mut env = Env::new();
        let expr = Expr::Let(
            var("x"),
            Box::new(lit_int(5)),
            Box::new(add(var_expr("x"), lit_int(1))),
        );
        assert_eq!(eval(&expr, &mut env, &d).unwrap(), Value::Int(6));
    }

    #[test]
    fn eval_forall() {
        let d = defs();
        let mut env = Env::new();
        let expr = Expr::Forall(
            var("x"),
            Box::new(set_enum(vec![lit_int(1), lit_int(2), lit_int(3)])),
            Box::new(Expr::Gt(Box::new(var_expr("x")), Box::new(lit_int(0)))),
        );
        assert_eq!(eval(&expr, &mut env, &d).unwrap(), Value::Bool(true));
    }

    #[test]
    fn eval_exists() {
        let d = defs();
        let mut env = Env::new();
        let expr = Expr::Exists(
            var("x"),
            Box::new(set_enum(vec![lit_int(1), lit_int(2), lit_int(3)])),
            Box::new(eq(var_expr("x"), lit_int(2))),
        );
        assert_eq!(eval(&expr, &mut env, &d).unwrap(), Value::Bool(true));
    }

    #[test]
    fn eval_function_definition() {
        let d = defs();
        let mut env = Env::new();
        let expr = Expr::FnDef(
            var("x"),
            Box::new(set_enum(vec![lit_int(1), lit_int(2)])),
            Box::new(add(var_expr("x"), lit_int(10))),
        );
        let result = eval(&expr, &mut env, &d).unwrap();
        let mut expected = std::collections::BTreeMap::new();
        expected.insert(Value::Int(1), Value::Int(11));
        expected.insert(Value::Int(2), Value::Int(12));
        assert_eq!(result, Value::func(expected));
        assert_eq!(
            result,
            Value::tuple(vec![Value::Int(11), Value::Int(12)]),
            "a function with domain 1..n is the sequence <<11, 12>>"
        );
    }

    #[test]
    fn eval_function_application() {
        let d = defs();
        let mut env = Env::new();
        let fn_def = Expr::FnDef(
            var("x"),
            Box::new(set_enum(vec![lit_int(1), lit_int(2)])),
            Box::new(add(var_expr("x"), lit_int(10))),
        );
        let app = Expr::FnApp(Box::new(fn_def), Box::new(lit_int(1)));
        assert_eq!(eval(&app, &mut env, &d).unwrap(), Value::Int(11));
    }

    #[test]
    fn eval_record_literal() {
        let d = defs();
        let mut env = Env::new();
        let expr = Expr::RecordLit(vec![(var("a"), lit_int(1)), (var("b"), lit_int(2))]);
        let result = eval(&expr, &mut env, &d).unwrap();
        if let Value::Record(r) = result {
            assert_eq!(r.get(&var("a")), Some(&Value::Int(1)));
            assert_eq!(r.get(&var("b")), Some(&Value::Int(2)));
        } else {
            panic!("expected Record");
        }
    }

    #[test]
    fn eval_tuple_literal() {
        let d = defs();
        let mut env = Env::new();
        let expr = Expr::TupleLit(vec![lit_int(10), lit_int(20)]);
        let result = eval(&expr, &mut env, &d).unwrap();
        assert_eq!(result, Value::tuple(vec![Value::Int(10), Value::Int(20)]));
    }

    #[test]
    fn eval_cardinality() {
        let d = defs();
        let mut env = Env::new();
        let expr = Expr::Cardinality(Box::new(set_enum(vec![lit_int(1), lit_int(2), lit_int(3)])));
        assert_eq!(eval(&expr, &mut env, &d).unwrap(), Value::Int(3));
    }

    #[test]
    fn eval_definition_call() {
        let mut d = defs();
        d.insert(
            var("Double"),
            (vec![var("n")], add(var_expr("n"), var_expr("n")).into()),
        );
        let mut env = Env::new();
        let expr = Expr::FnCall(var("Double"), vec![lit_int(5)]);
        assert_eq!(eval(&expr, &mut env, &d).unwrap(), Value::Int(10));
    }

    #[test]
    fn eval_division_by_zero() {
        let d = defs();
        let mut env = Env::new();
        let expr = Expr::Div(Box::new(lit_int(10)), Box::new(lit_int(0)));
        let result = eval(&expr, &mut env, &d);
        assert!(result.is_err());
    }

    #[test]
    fn state_to_env_roundtrip() {
        let vars = vec![var("x"), var("y")];
        let state = State {
            values: vec![Value::Int(1), Value::Int(2)],
        };
        let env = state_to_env(&state, &vars);
        assert_eq!(env.get(&var("x")), Some(&Value::Int(1)));
        assert_eq!(env.get(&var("y")), Some(&Value::Int(2)));
    }

    #[test]
    fn a_primed_operator_reads_every_state_variable_in_the_next_state() {
        let both = eq(
            Expr::Add(Box::new(var_expr("x")), Box::new(var_expr("y"))),
            lit_int(3),
        );
        let mut defs = Definitions::new();
        defs.insert(var("Both"), (vec![], Arc::new(both)));
        let mut env = Env::new();
        env.insert(var("x"), Value::Int(0));
        env.insert(var("y"), Value::Int(0));
        env.insert(var("x'"), Value::Int(1));
        let vars = [var("x"), var("y")];
        let error =
            with_state_vars(&vars, || eval(&prime_expr("Both"), &mut env, &defs)).unwrap_err();
        assert!(
            error.to_string().contains("y has no next-state value"),
            "y' is not bound, so Both' cannot be evaluated: {error}"
        );
        env.insert(var("y'"), Value::Int(2));
        assert_eq!(
            with_state_vars(&vars, || eval(&prime_expr("Both"), &mut env, &defs)).unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            env.get(&var("x")),
            Some(&Value::Int(0)),
            "the current state is restored"
        );
    }

    #[test]
    fn enabled_is_evaluated_from_the_environment_anywhere_in_an_expression() {
        let vars = vec![var("x"), var("y")];
        let mut env = Env::new();
        env.insert(var("x"), Value::Int(0));
        env.insert(var("y"), Value::Int(0));
        let defs = Definitions::new();
        let context = EvalContext {
            state_vars: vars.clone(),
        };
        let only_x = eq(
            prime_expr("x"),
            Expr::Add(Box::new(var_expr("x")), Box::new(lit_int(1))),
        );
        let enabled = |action: Expr| Expr::EnabledOp(Box::new(action));
        let angle = |subscript: Expr| {
            enabled(Expr::DiamondAction(
                Box::new(only_x.clone()),
                Box::new(subscript),
            ))
        };
        let equiv = Expr::Equiv(Box::new(enabled(only_x.clone())), Box::new(lit_bool(true)));
        assert_eq!(
            eval_with_context(&equiv, &mut env, &defs, &context).unwrap(),
            Value::Bool(true),
            "ENABLED under <=>, of an action that leaves y unassigned"
        );
        assert_eq!(
            eval_with_context(&angle(var_expr("x")), &mut env, &defs, &context).unwrap(),
            Value::Bool(true),
            "<<A>>_x: A determines x, the only variable of the subscript"
        );
        let both = Expr::TupleLit(vec![var_expr("x"), var_expr("y")]);
        let error = eval_with_context(&angle(both), &mut env, &defs, &context).unwrap_err();
        assert!(
            error.to_string().contains("leaves y unassigned"),
            "<<A>>_<<x, y>> depends on y, which A leaves unassigned: {error}"
        );
        assert!(
            eval(&enabled(only_x), &mut env, &defs).is_err(),
            "outside eval_with_context ENABLED has no state to read"
        );
    }
}
