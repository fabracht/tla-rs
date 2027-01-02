mod constant_level;
mod error;
mod expr;
pub(crate) mod lexing;
mod precedence;
mod primary;
mod spec;
mod standard_names;
mod standard_text;
mod subexpression;

pub(crate) use self::constant_level::can_branch;
pub use self::error::ParseError;
pub use self::lexing::Parser;
pub(crate) use self::spec::sany_argument_count;
pub(crate) use self::standard_text::standard_text_imports;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::ast::{Expr, Spec};
use crate::span::Spanned;

pub(crate) type Result<T> = std::result::Result<T, ParseError>;

/// Operator substitutions from a cfg (`Op <- Def`, `Op <- [M] Def`), keyed by
/// `Op`: one for each definition of `Op` that is replaced.
pub type OperatorOverrides = BTreeMap<Arc<str>, Vec<Override>>;

/// The replacement of one definition of an operator: the module holding it
/// (`None` for a built-in) and the modules whose uses of the operator name it,
/// those that see no other definition of it. As in TLC, that definition is
/// replaced wherever it is used; a module that sees another definition of the
/// same name keeps it. `names_for_root` holds when a cfg directive naming the
/// operator in the root (`INVARIANT Op`, `SYMMETRY Op`) means the replacement:
/// one of the definition the root sees, not scoped to a module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Override {
    pub target: Arc<str>,
    pub home: Option<Arc<str>>,
    pub users: BTreeSet<Arc<str>>,
    pub names_for_root: bool,
}

/// The replacement among `replacements` that reaches the module `module`: the
/// one of the definition `module` holds itself, when one replaces it (a copy
/// it holds through an `INSTANCE` is replaced in place of the definition it
/// copies), else the nearest one whose users include `module`: the copy it
/// reaches before the definition that copy is made of, which every module
/// reaching the copy reaches too. Of a substitution without a module and one
/// scoped to a module that replace the same definition, the uses see the
/// first.
pub fn replacement_in<'a>(replacements: &'a [Override], module: &str) -> Option<&'a Override> {
    let reaches = |replaced: &Override| {
        replaced.home.as_deref() == Some(module) || replaced.users.contains(module)
    };
    let nearest = replacements
        .iter()
        .find(|replaced| replaced.home.as_deref() == Some(module))
        .or_else(|| {
            replacements
                .iter()
                .filter(|replaced| replaced.users.contains(module))
                .min_by_key(|replaced| replaced.users.len())
        })?;
    replacements
        .iter()
        .find(|replaced| {
            replaced.names_for_root && replaced.home == nearest.home && reaches(replaced)
        })
        .or(Some(nearest))
}

/// The replacement scoped to a module among `replacements` of the definition
/// whose replacement reaches `module` ([`replacement_in`]): TLC records it on
/// the definition itself, so an instance of `module` shows it through `I!Op`
/// even where a substitution without a module replaces the uses.
pub fn scoped_replacement_in<'a>(
    replacements: &'a [Override],
    module: &str,
) -> Option<&'a Override> {
    let found = replacement_in(replacements, module)?;
    match found.names_for_root {
        false => Some(found),
        true => replacements
            .iter()
            .find(|replaced| !replaced.names_for_root && replaced.home == found.home),
    }
}

/// The name in the `---- MODULE Name ----` header of `input`, which the lexer
/// skips as layout.
pub fn module_name(input: &str) -> Option<Arc<str>> {
    input.lines().find_map(|line| {
        let mut words = line.trim().trim_start_matches('-').split_whitespace();
        (line.trim_start().starts_with("----") && words.next() == Some("MODULE"))
            .then(|| words.next())
            .flatten()
            .map(|name| Arc::from(name.trim_end_matches('-')))
    })
}

/// The argument count of a built-in operator a cfg may substitute: a keyword of the
/// standard modules.
pub fn builtin_arity(name: &str) -> Option<usize> {
    crate::lexer::builtin_operator_arity(name)
}

/// The operator `name` of a standard module, one that [`builtin_arity`] knows, as a definition.
pub(crate) fn builtin_definition(name: &str) -> Option<(Vec<Arc<str>>, Expr)> {
    let written: Vec<Arc<str>> = (1..=builtin_arity(name)?)
        .map(|argument| format!("argument{argument}").into())
        .collect();
    let body = match written.as_slice() {
        [] => parse_expr(name).ok()?,
        _ => parse_expr(&format!("{name}({})", written.join(", "))).ok()?,
    };
    let params: Vec<Arc<str>> = written
        .iter()
        .map(|param| format!("{param}$").into())
        .collect();
    let renames: Vec<(Arc<str>, Expr)> = (written.into_iter())
        .zip(params.iter().cloned().map(Expr::Var))
        .collect();
    let body = crate::substitution::substitute_expr(&body, &renames);
    Some((params, body))
}

/// The names of the standard modules' operators that the lexer reads as keywords.
pub(crate) fn standard_names() -> impl Iterator<Item = &'static str> {
    crate::lexer::builtin_operators().map(|(name, _)| name)
}

pub fn parse(input: &str) -> Result<Spec> {
    parse_with_warnings(input).map(|(spec, _)| spec)
}

pub fn parse_with_warnings(input: &str) -> Result<(Spec, Vec<Spanned<String>>)> {
    parse_with_overrides(input, &OperatorOverrides::new())
}

/// [`parse_with_warnings`] with every use and definition of an operator in
/// `overrides` referring to its replacement.
pub fn parse_with_overrides(
    input: &str,
    overrides: &OperatorOverrides,
) -> Result<(Spec, Vec<Spanned<String>>)> {
    parse_with_infix_symbols(input, overrides, &BTreeSet::new())
}

/// The warning for a `/` parsed as integer division, which a spec that extends
/// a definition of `/` (the Reals module's) does not apply.
pub const SLASH_DIVISION_WARNING: &str = "`/` is treated as integer division (like `\\div`); in TLA+ `/` is real \
     division from the Reals module, which TLC cannot evaluate and tla-rs \
     does not support — use `\\div` for integer division to silence this";

/// The error for a `/` that no definition reaches in a spec that defines `/`
/// somewhere: SANY finds no definition for it, and it is not integer division.
pub const SLASH_OUT_OF_SCOPE: &str = "could not find a definition of `/` where it is used: the spec \
     defines `/` only where this use cannot see it";

/// Infix symbols a module can define although they are built in. A module that
/// extends one defining them must be parsed knowing it, since a use of a built-in
/// symbol parses to the built-in operator.
pub const REDEFINABLE_INFIX_SYMBOLS: [&str; 9] =
    ["oplus", "ominus", "o", ":>", "@@", "/", "&", "|", "$"];

/// [`parse_with_overrides`] for a module whose uses of the built-in infix
/// `symbols`, each given as its [`infix_key`](crate::ast::infix_key), and of the
/// [`standard_names`] among them refer to definitions or declarations it imports. They can
/// hold the
/// [`imported_constant_key`](crate::ast::imported_constant_key) or the
/// [`imported_candidate_key`](crate::ast::imported_candidate_key) of other names too.
pub fn parse_with_infix_symbols(
    input: &str,
    overrides: &OperatorOverrides,
    symbols: &BTreeSet<Arc<str>>,
) -> Result<(Spec, Vec<Spanned<String>>)> {
    let (mut spec, warnings) = parse_module(input, overrides, symbols, &BTreeSet::new())?;
    crate::scopes::separate_names(&mut spec);
    Ok((spec, warnings))
}

/// [`parse_with_warnings`] for a spec that
/// [`crate::modules::merge_root_declarations`] completes, as [`parse_module`].
pub fn parse_root(input: &str) -> Result<(Spec, Vec<Spanned<String>>)> {
    parse_root_with_overrides(input, &OperatorOverrides::new())
}

/// [`parse_with_overrides`] for a spec that
/// [`crate::modules::merge_extended_declarations`] completes, as [`parse_module`].
pub fn parse_root_with_overrides(
    input: &str,
    overrides: &OperatorOverrides,
) -> Result<(Spec, Vec<Spanned<String>>)> {
    parse_module(input, overrides, &BTreeSet::new(), &BTreeSet::new())
}

/// [`parse_with_infix_symbols`] for a module that also defines each of the
/// subexpression names in `selections` whose base it defines, as
/// [`crate::ast::Selection::name`]. The names of its binders are as written: they are kept
/// apart from others when it is merged with the modules it extends, which declare some.
pub fn parse_module(
    input: &str,
    overrides: &OperatorOverrides,
    symbols: &BTreeSet<Arc<str>>,
    selections: &BTreeSet<crate::ast::Selection>,
) -> Result<(Spec, Vec<Spanned<String>>)> {
    let (mut spec, warnings) = parse_as_written(input, overrides, symbols, selections)?;
    crate::primed_bindings::substitute_in_spec(&mut spec);
    Ok((spec, warnings))
}

/// The declarations and definitions of the module `input`, not to be checked: the `LET`
/// names that its operators prime are not replaced.
pub(crate) fn parse_declarations(input: &str) -> Result<Spec> {
    let none = OperatorOverrides::default();
    parse_as_written(input, &none, &BTreeSet::new(), &BTreeSet::new()).map(|(spec, _)| spec)
}

fn parse_as_written(
    input: &str,
    overrides: &OperatorOverrides,
    symbols: &BTreeSet<Arc<str>>,
    selections: &BTreeSet<crate::ast::Selection>,
) -> Result<(Spec, Vec<Spanned<String>>)> {
    let mut parser = Parser::new(input)?;
    parser.operator_overrides = overrides.clone();
    let of_native = parser.leave_native_definitions(symbols);
    for symbol in symbols {
        if **symbol == *crate::ast::SIDE_EFFECT_KEY {
            parser.has_side_effect = true;
        } else if **symbol == *crate::ast::RANDOM_KEY {
            parser.chooses_at_random = true;
        } else if let Some((path, name, is_standard)) = crate::ast::extended_name(symbol) {
            let extended = parser.extended_names.entry(path.into()).or_default();
            extended.insert(name.into(), is_standard);
        } else if let Some(module) = symbol.strip_suffix(crate::ast::REPLACED_ENDING) {
            parser.replaced_modules.insert(module.into());
        } else if let Some(name) = symbol.strip_prefix('!') {
            parser.selected_operators.insert(name.into());
        } else if let Some(name) = symbol.strip_suffix(crate::ast::RANDOM_KEY) {
            parser.random_constants.insert(name.into());
        } else if symbol.ends_with(crate::ast::USED_STANDARD_ENDING) {
            continue;
        } else if let Some(candidate) = symbol.strip_suffix("(?)") {
            parser.imported_candidates.insert(candidate.into());
        } else if let Some(constant) = symbol.strip_suffix("()") {
            parser.imported_constants.insert(constant.into());
        } else {
            parser.user_infix_ops.insert(symbol.clone());
        }
    }
    parser.name_own_operators();
    parser.used_standard.extend(of_native);
    parser.requested_selections = selections.clone();
    let spec = parser.parse_spec()?;
    let warnings = parser.take_warnings();
    if let Some(unclosed) = parser.unclosed_module.take() {
        return Err(parser.first_definition_error.take().unwrap_or(unclosed));
    }
    Ok((spec, warnings))
}

pub fn parse_expr(input: &str) -> Result<Expr> {
    parse_expr_with(
        input,
        &OperatorOverrides::new(),
        BTreeSet::new(),
        Vec::new(),
    )
}

/// [`parse_expr`] for an expression about `spec`: an operator that the cfg replaces in the
/// root module refers to its replacement, and a name that is built in elsewhere to what `spec`
/// defines or declares under it.
pub(crate) fn parse_expr_about(input: &str, spec: &Spec) -> Result<Expr> {
    let is_own = |name: &&str| {
        spec.definitions.contains_key(*name)
            || spec
                .vars
                .iter()
                .chain(&spec.constants)
                .any(|own| **own == **name)
    };
    let own: BTreeSet<Arc<str>> = standard_names().filter(is_own).map(Arc::from).collect();
    parse_expr_with(input, &spec.operator_overrides, own, spec.instances.clone())
}

fn parse_expr_with(
    input: &str,
    overrides: &OperatorOverrides,
    own: BTreeSet<Arc<str>>,
    instances: Vec<crate::ast::InstanceDecl>,
) -> Result<Expr> {
    let module: Arc<str> = "expression".into();
    let mut parser = Parser::new(input)?;
    parser.instances = instances;
    parser.user_infix_ops = own;
    parser.name_own_operators();
    parser.operator_overrides = overrides
        .iter()
        .filter_map(|(name, replacements)| {
            let replaced = replacements.iter().find(|r| r.names_for_root)?;
            let here = Override {
                users: BTreeSet::from([module.clone()]),
                ..replaced.clone()
            };
            Some((name.clone(), vec![here]))
        })
        .collect();
    parser.module_name = Some(module);
    let expr = parser.parse_expr()?;
    Ok(match parser.operator_overrides.is_empty() {
        true => expr,
        false => parser.rename_overridden(&[], &expr).1,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    #[test]
    fn parse_simple_expr() {
        let expr = parse_expr("x + 1").unwrap();
        assert!(matches!(expr, Expr::Add(_, _)));
    }

    #[test]
    fn postfix_operators_follow_a_builtin_application() {
        let (spec, warnings) = parse_with_warnings(
            "---- MODULE M ----\nEXTENDS Sequences\nVARIABLES s, r\n\
             Primed == Len(s)'\nIndexed == Head(s)[2]\nField == Head(r).a\n====\n",
        )
        .unwrap();
        assert!(warnings.is_empty(), "{warnings:?}");
        let body = |name: &str| spec.definitions.get(name).map(|(_, b)| (**b).clone());
        assert!(
            matches!(body("Primed"), Some(Expr::Len(inner)) if matches!(*inner, Expr::Prime(_))),
            "Len(s)' is Len(s'): {:?}",
            body("Primed")
        );
        assert!(
            matches!(body("Indexed"), Some(Expr::TupleAccess(inner, 1)) if matches!(*inner, Expr::Head(_))),
            "{:?}",
            body("Indexed")
        );
        assert!(
            matches!(body("Field"), Some(Expr::RecordAccess(inner, ref field)) if matches!(*inner, Expr::Head(_)) && field.as_ref() == "a"),
            "{:?}",
            body("Field")
        );
    }

    #[test]
    fn a_box_action_outside_always_is_a_step_or_a_stutter() {
        let named = parse_expr("[x' > x]_<<x, y>>").unwrap();
        assert!(
            matches!(&named, Expr::Or(_, unchanged) if matches!(unchanged.as_ref(), Expr::Unchanged(names) if names.len() == 2)),
            "{named:?}"
        );
        let expression = parse_expr("[x' > x]_(x + y)").unwrap();
        assert!(
            matches!(&expression, Expr::Or(_, unchanged) if matches!(unchanged.as_ref(), Expr::Eq(_, _))),
            "{expression:?}"
        );
        assert!(matches!(
            parse_expr("ENABLED [x' > x]_x").unwrap(),
            Expr::EnabledOp(_)
        ));
    }

    #[test]
    fn parse_primed_var() {
        let expr = parse_expr("x' = x + 1").unwrap();
        assert!(matches!(expr, Expr::Eq(_, _)));
    }

    #[test]
    fn prime_distributes_over_defined_operator() {
        let (spec, _) =
            parse_with_warnings("---- MODULE M ----\nVARIABLES x\nNN == x >= 0\nP == NN'\n====\n")
                .unwrap();
        let body = spec.definitions.get("P").map(|(_, b)| (**b).clone());
        match body {
            Some(Expr::Ge(l, r)) => {
                assert!(
                    matches!(*l, Expr::Prime(_)),
                    "state var must be primed: {l:?}"
                );
                assert!(matches!(*r, Expr::Lit(_)));
            }
            other => panic!("expected `x' >= 0`, got {other:?}"),
        }
    }

    #[test]
    fn slash_division_warns_but_div_does_not() {
        let (_, warnings) =
            parse_with_warnings("---- MODULE M ----\nVARIABLES x\nA == (7 / 2) + (9 / 4)\n====\n")
                .unwrap();
        assert_eq!(
            warnings.len(),
            1,
            "two `/` uses must yield exactly one warning: {warnings:?}"
        );
        assert!(warnings[0].value.contains("integer division"));

        let (_, none) =
            parse_with_warnings("---- MODULE M ----\nVARIABLES x\nA == 7 \\div 2\n====\n").unwrap();
        assert!(none.is_empty(), "`\\div` must not warn: {none:?}");
    }

    #[test]
    fn parse_set_range() {
        let expr = parse_expr("1..5").unwrap();
        assert!(matches!(expr, Expr::SetRange(_, _)));
    }

    #[test]
    fn line_and_column_from_byte_offset() {
        let parser = Parser::new("ab\ncde\nf").unwrap();
        let at = |o| (parser.source.line_col(o).0 - 1, parser.column_of(o));
        assert_eq!(at(0), (0, 0));
        assert_eq!(at(1), (0, 1));
        assert_eq!(at(3), (1, 0));
        assert_eq!(at(5), (1, 2));
        assert_eq!(at(7), (2, 0));
    }

    #[test]
    fn parse_set_enum() {
        let expr = parse_expr("{1, 2, 3}").unwrap();
        if let Expr::SetEnum(elems) = expr {
            assert_eq!(elems.len(), 3);
        } else {
            panic!("expected SetEnum");
        }
    }

    #[test]
    fn parse_exists() {
        let expr = parse_expr("\\E x \\in {1, 2} : x > 0").unwrap();
        assert!(matches!(expr, Expr::Exists(_, _, _)));
    }

    #[test]
    fn parse_unchanged() {
        let expr = parse_expr("UNCHANGED <<x, y>>").unwrap();
        if let Expr::Unchanged(vars) = expr {
            assert_eq!(vars.len(), 2);
        } else {
            panic!("expected Unchanged");
        }
    }

    #[test]
    fn primed_unchanged_operand_error_ends_at_the_operand() {
        let source = "UNCHANGED (x' + 1) /\\ y = 1";
        let span = parse_expr(source)
            .err()
            .and_then(|error| error.span)
            .expect("a primed UNCHANGED operand is rejected with a span");
        assert_eq!(&source[span.start as usize..span.end as usize], "(x' + 1)");
    }

    #[test]
    fn unchanged_of_a_parenthesized_operand_is_the_operand_unchanged() {
        for source in [
            "UNCHANGED (<<x, y>>)",
            "UNCHANGED ((<<x, y>>))",
            "UNCHANGED (x)",
        ] {
            let bare = source.replace(['(', ')'], "");
            assert_eq!(
                format!("{:?}", parse_expr(source).unwrap()),
                format!("{:?}", parse_expr(&bare).unwrap()),
                "{source}"
            );
        }
        assert!(matches!(
            parse_expr("UNCHANGED (f[1])").unwrap(),
            Expr::Eq(_, _)
        ));
        assert!(parse_expr("UNCHANGED (<<x, y>>").is_err());
    }

    #[test]
    fn always_of_a_parenthesized_box_action_is_the_box_action() {
        let bare = format!("{:?}", parse_expr("[][x' > x]_<<x, y>>").unwrap());
        for source in [
            "[]([x' > x]_<<x, y>>)",
            "[]([x' > x]_(<<x, y>>))",
            "[](([x' > x]_<<x, y>>))",
        ] {
            let parsed = parse_expr(source).unwrap();
            assert!(matches!(parsed, Expr::BoxAction(_, _)), "{source}");
            assert_eq!(format!("{parsed:?}"), bare, "{source}");
        }
        let conjunction = parse_expr("x = 0 /\\ []([x' > x]_x) /\\ y = 0").unwrap();
        assert!(
            matches!(&conjunction, Expr::And(left, _) if matches!(left.as_ref(), Expr::And(_, action) if matches!(action.as_ref(), Expr::BoxAction(_, _)))),
            "{conjunction:?}"
        );
        assert!(matches!(
            parse_expr("[]([f EXCEPT ![1] = 2] = f)").unwrap(),
            Expr::Always(_)
        ));
        assert!(matches!(parse_expr("[](x > 0)").unwrap(), Expr::Always(_)));
    }

    #[test]
    fn parse_if_then_else() {
        let expr = parse_expr("IF x > 0 THEN x ELSE 0").unwrap();
        assert!(matches!(expr, Expr::If(_, _, _)));
    }

    #[test]
    fn parse_if_with_conjunction_list() {
        let expr =
            parse_expr("IF x < 5 THEN /\\ x' = x + 1 /\\ y' = y ELSE /\\ x' = x /\\ y' = y + 1")
                .unwrap();
        if let Expr::If(_, then_br, else_br) = expr {
            assert!(matches!(*then_br, Expr::And(_, _)));
            assert!(matches!(*else_br, Expr::And(_, _)));
        } else {
            panic!("expected If");
        }
    }

    #[test]
    fn parse_if_condition_with_or() {
        let expr = parse_expr("IF x > 5 \\/ y > 5 THEN 1 ELSE 0").unwrap();
        if let Expr::If(cond, _, _) = expr {
            assert!(matches!(*cond, Expr::Or(_, _)));
        } else {
            panic!("expected If");
        }
    }

    #[test]
    fn parse_if_condition_with_and() {
        let expr = parse_expr("IF x > 0 /\\ y > 0 THEN 1 ELSE 0").unwrap();
        if let Expr::If(cond, _, _) = expr {
            assert!(matches!(*cond, Expr::And(_, _)));
        } else {
            panic!("expected If");
        }
    }

    #[test]
    fn parse_fn_def() {
        let expr = parse_expr("[x \\in {1, 2} |-> x + 1]").unwrap();
        assert!(matches!(expr, Expr::FnDef(_, _, _)));
    }

    #[test]
    fn a_function_of_several_bound_variables_ranges_over_their_product() {
        for source in [
            "[a \\in S, b \\in T |-> a + b]",
            "[a, b \\in S |-> a + b]",
            "[a \\in S, <<b, c>> \\in T |-> a + b + c]",
        ] {
            let Ok(Expr::FnDef(_, domain, _)) = parse_expr(source) else {
                panic!("{source} is a function");
            };
            assert!(
                matches!(domain.as_ref(), Expr::Cartesian(sets) if sets.len() == 2),
                "{source}: {domain:?}"
            );
        }
    }

    #[test]
    fn an_application_to_several_arguments_applies_to_their_tuple() {
        let expr = parse_expr("f[a, b]").unwrap();
        assert_eq!(
            expr,
            Expr::FnApp(
                Box::new(Expr::Var("f".into())),
                Box::new(Expr::TupleLit(vec![
                    Expr::Var("a".into()),
                    Expr::Var("b".into())
                ]))
            )
        );
        let Ok(Expr::Except(_, updates)) = parse_expr("[f EXCEPT ![a, b] = 1]") else {
            panic!("an EXCEPT");
        };
        assert!(matches!(&updates[0].0[0], Expr::TupleLit(keys) if keys.len() == 2));
    }

    #[test]
    fn a_parenthesized_product_is_a_component_of_the_product() {
        let Ok(Expr::Cartesian(sets)) = parse_expr("(A \\X B) \\X C") else {
            panic!("a product");
        };
        assert_eq!(sets.len(), 2);
        assert!(matches!(&sets[0], Expr::Cartesian(inner) if inner.len() == 2));
        let Ok(Expr::Cartesian(sets)) = parse_expr("A \\X B \\X C") else {
            panic!("a product");
        };
        assert_eq!(sets.len(), 3);
    }

    #[test]
    fn a_top_level_function_definition_is_a_definition() {
        let spec = parse(
            "VARIABLE x\nfact[n \\in Nat] == IF n = 0 THEN 1 ELSE n * fact[n - 1]\nsum[a \\in S, b \\in T] == a + b\nInit == x = 0\nNext == x' = x",
        )
        .expect("both function definitions parse");
        for name in ["fact", "sum"] {
            let (params, body) = &spec.definitions[name];
            assert!(params.is_empty(), "{name}");
            assert!(matches!(body.as_ref(), Expr::FnDef(..)), "{name}: {body:?}");
        }
        assert!(spec.next.is_some());
    }

    #[test]
    fn a_function_definition_is_not_taken_for_an_invariant_or_the_behavior() {
        let spec = parse(
            "VARIABLE x\nInvCount[i \\in 1..2] == i * 2\nInit[i \\in 1..2] == i\nPairSpec[i \\in 1..2] == i\nInv == x = 0",
        )
        .expect("the functions parse");
        assert_eq!(spec.invariants.len(), 1);
        assert!(spec.init.is_none());
        for name in ["InvCount", "Init", "PairSpec"] {
            assert!(spec.definitions.contains_key(name), "{name}");
        }
    }

    #[test]
    fn parse_record() {
        let expr = parse_expr("[a |-> 1, b |-> 2]").unwrap();
        if let Expr::RecordLit(fields) = expr {
            assert_eq!(fields.len(), 2);
        } else {
            panic!("expected RecordLit");
        }
    }

    #[test]
    fn parse_tuple() {
        let expr = parse_expr("<<1, 2, 3>>").unwrap();
        if let Expr::TupleLit(elems) = expr {
            assert_eq!(elems.len(), 3);
        } else {
            panic!("expected TupleLit");
        }
    }

    #[test]
    fn parse_inline_and_within_conjunction_list() {
        let input = "/\\ a \\in S /\\ b > 0\n/\\ c \\in T /\\ d > 1";
        let expr = parse_expr(input).unwrap();
        if let Expr::And(left, right) = expr {
            assert!(matches!(*left, Expr::And(_, _)));
            assert!(matches!(*right, Expr::And(_, _)));
        } else {
            panic!("expected top-level And");
        }
    }

    #[test]
    fn parse_simple_infix_and() {
        let expr = parse_expr("a /\\ b /\\ c").unwrap();
        assert!(matches!(expr, Expr::And(_, _)));
    }

    #[test]
    fn exists_in_conjunction_list_does_not_absorb_outer_conjuncts() {
        let input = "\
/\\ \\E x \\in {1, 2}:
      /\\ x > 0
/\\ y' = y + 1
/\\ z' = z";
        let expr = parse_expr(input).unwrap();
        fn count_and_nodes(e: &Expr) -> usize {
            match e {
                Expr::And(l, r) => 1 + count_and_nodes(l) + count_and_nodes(r),
                _ => 0,
            }
        }
        let top_and_count = count_and_nodes(&expr);
        assert_eq!(
            top_and_count, 2,
            "outer conjunction list should have 3 items (2 And nodes)"
        );
        if let Expr::And(left, _) = &expr {
            if let Expr::And(inner_left, _) = left.as_ref() {
                assert!(
                    matches!(inner_left.as_ref(), Expr::Exists(_, _, _)),
                    "first conjunct should be Exists, got {:?}",
                    inner_left
                );
            } else {
                panic!("expected nested And, got {:?}", left);
            }
        } else {
            panic!("expected top-level And");
        }
    }

    fn disjuncts(e: &Expr) -> usize {
        match e {
            Expr::Or(l, r) => disjuncts(l) + disjuncts(r),
            _ => 1,
        }
    }

    #[test]
    fn disjunct_right_of_the_bullet_continues_the_quantifier_body() {
        let input = r"\/ \E i \in {1, 2} : x' = i \/ x' = -i
      \/ x' = 9
\/ x' = 0";
        let expr = parse_expr(input).unwrap();
        let Expr::Or(first, _) = &expr else {
            panic!("expected a two-item list, got {expr:?}");
        };
        let Expr::Exists(_, _, body) = first.as_ref() else {
            panic!("expected the first item to be the quantifier, got {first:?}");
        };
        assert_eq!(disjuncts(body), 3, "the continued line is part of the body");
        assert_eq!(disjuncts(&expr), 2);
    }

    #[test]
    fn disjunct_right_of_a_conjunct_bullet_continues_the_quantifier_body() {
        let input = r"/\ x # 100
/\ \E i \in {1, 2} : x' = i
     \/ x' = -i";
        let expr = parse_expr(input).unwrap();
        let Expr::And(_, second) = &expr else {
            panic!("expected a two-item list, got {expr:?}");
        };
        let Expr::Exists(_, _, body) = second.as_ref() else {
            panic!("expected the second conjunct to be the quantifier, got {second:?}");
        };
        assert_eq!(
            disjuncts(body),
            2,
            "the bound `i` is in scope on the next line"
        );
    }

    #[test]
    fn disjunct_right_of_the_bullet_continues_the_else_branch() {
        let input = r"\/ IF x > 3 THEN x' = 1 ELSE x' = 2 \/ x' = 3
      \/ x' = 4
\/ x' = 0";
        let expr = parse_expr(input).unwrap();
        let Expr::Or(first, _) = &expr else {
            panic!("expected a two-item list, got {expr:?}");
        };
        let Expr::If(_, _, else_branch) = first.as_ref() else {
            panic!("expected the first item to be IF, got {first:?}");
        };
        assert_eq!(disjuncts(else_branch), 3);
    }

    #[test]
    fn let_in_a_branch_bullet_ends_at_the_next_bullet() {
        let input = r"IF x = 0
THEN /\ y' = LET k == TRUE IN k
     /\ x' = x + 1
ELSE /\ x' = LET k == 2 IN k
     /\ y' = FALSE";
        let expr = parse_expr(input).unwrap();
        let Expr::If(_, then_branch, else_branch) = &expr else {
            panic!("expected IF, got {expr:?}");
        };
        assert_eq!(conjuncts(then_branch), 2, "got {then_branch:?}");
        assert_eq!(conjuncts(else_branch), 2, "got {else_branch:?}");
    }

    fn then_branch_conjuncts(input: &str) -> usize {
        let expr = parse_expr(input).unwrap();
        let Expr::If(_, then_branch, _) = &expr else {
            panic!("expected IF, got {expr:?}");
        };
        conjuncts(then_branch)
    }

    #[test]
    fn infix_conjunction_on_a_later_branch_bullet_stays_in_its_item() {
        let input = r"IF x = 0
THEN /\ x' = 1
     /\ y' = 1 /\ TRUE
ELSE UNCHANGED x";
        assert_eq!(then_branch_conjuncts(input), 3);
    }

    #[test]
    fn implication_in_a_branch_bullet_stays_in_its_item() {
        let input = r"IF x = 0
THEN /\ y = 2 => x = 0
     /\ y = 2
ELSE TRUE";
        let expr = parse_expr(input).unwrap();
        let Expr::If(_, then_branch, _) = &expr else {
            panic!("expected IF, got {expr:?}");
        };
        let Expr::And(first, _) = then_branch.as_ref() else {
            panic!("expected a two-item list, got {then_branch:?}");
        };
        assert!(matches!(first.as_ref(), Expr::Implies(..)), "got {first:?}");
    }

    #[test]
    fn disjunct_right_of_a_branch_bullet_continues_its_item() {
        let input = r"IF x = 0
THEN /\ y' \in {1, 2}
        \/ y' = 3
     /\ x' = 1
ELSE UNCHANGED x";
        let expr = parse_expr(input).unwrap();
        let Expr::If(_, then_branch, _) = &expr else {
            panic!("expected IF, got {expr:?}");
        };
        let Expr::And(first, _) = then_branch.as_ref() else {
            panic!("expected a two-item list, got {then_branch:?}");
        };
        assert_eq!(disjuncts(first), 2);
    }

    #[test]
    fn label_on_a_later_branch_bullet_is_accepted() {
        let input = r"IF x = 0
THEN /\ x' = 1
     /\ lbl :: y' = 1
ELSE UNCHANGED x";
        assert_eq!(then_branch_conjuncts(input), 2);
    }

    #[test]
    fn label_on_a_disjunct_that_continues_an_else_branch() {
        let input = r"IF x = 0 THEN x' = 1 ELSE x' = 0
     \/ lbl :: x' = 3";
        let expr = parse_expr(input).unwrap();
        let Expr::If(_, _, else_branch) = &expr else {
            panic!("the disjunct continues the ELSE branch, got {expr:?}");
        };
        let Expr::Or(_, labeled) = else_branch.as_ref() else {
            panic!("expected two disjuncts, got {else_branch:?}");
        };
        assert!(
            matches!(labeled.as_ref(), Expr::LabeledAction(name, _) if name.as_ref() == "lbl"),
            "got {labeled:?}"
        );
    }

    #[test]
    fn quantifier_in_a_bulleted_if_condition_ends_at_the_next_bullet() {
        let input = r"IF /\ \A i \in {} : FALSE
   /\ FALSE
THEN x' = 1 ELSE x' = 2";
        let expr = parse_expr(input).unwrap();
        let Expr::If(cond, _, _) = &expr else {
            panic!("expected IF, got {expr:?}");
        };
        let Expr::And(first, _) = cond.as_ref() else {
            panic!("expected a two-item condition, got {cond:?}");
        };
        assert!(matches!(first.as_ref(), Expr::Forall(..)), "got {first:?}");
    }

    #[test]
    fn conjunct_left_of_a_bulleted_if_condition_continues_it() {
        let input = r"IF /\ x < 2
   /\ y = 0
 /\ z = 0
THEN x' = 1 ELSE x' = 2";
        let expr = parse_expr(input).unwrap();
        let Expr::If(cond, _, _) = &expr else {
            panic!("expected IF, got {expr:?}");
        };
        assert_eq!(conjuncts(cond), 3, "got {cond:?}");
    }

    #[test]
    fn implication_after_a_continued_if_condition_takes_the_whole_condition() {
        let input = r"IF /\ x < 2
   /\ y = 0
 /\ TRUE => FALSE
THEN x' = 1 ELSE x' = 2";
        let expr = parse_expr(input).unwrap();
        let Expr::If(cond, _, _) = &expr else {
            panic!("expected IF, got {expr:?}");
        };
        let Expr::Implies(left, _) = cond.as_ref() else {
            panic!("=> takes the whole condition, got {cond:?}");
        };
        assert_eq!(conjuncts(left), 3, "got {left:?}");
    }

    #[test]
    fn label_after_an_infix_conjunction_covers_the_rest_of_the_branch() {
        let input = r"IF x = 0 THEN x' = 1 ELSE FALSE /\ lbl :: FALSE \/ x' = 2";
        let expr = parse_expr(input).unwrap();
        let Expr::If(_, _, else_branch) = &expr else {
            panic!("expected IF, got {expr:?}");
        };
        let Expr::And(_, labeled) = else_branch.as_ref() else {
            panic!("expected FALSE /\\ (labeled), got {else_branch:?}");
        };
        let Expr::LabeledAction(_, body) = labeled.as_ref() else {
            panic!("expected the label, got {labeled:?}");
        };
        assert_eq!(disjuncts(body), 2, "got {body:?}");
    }

    #[test]
    fn label_inside_parentheses_labels_the_parenthesized_expression() {
        let expr = parse_expr("(lbl :: x) >= 0").unwrap();
        let Expr::Ge(left, _) = &expr else {
            panic!("expected a comparison, got {expr:?}");
        };
        assert!(
            matches!(left.as_ref(), Expr::LabeledAction(name, _) if name.as_ref() == "lbl"),
            "got {left:?}"
        );
    }

    #[test]
    fn label_on_the_right_operand_of_an_infix_conjunction_is_accepted() {
        let expr = parse_expr("x < 5 /\\ lbl :: x' = x + 1").unwrap();
        let Expr::And(_, labeled) = &expr else {
            panic!("expected a conjunction, got {expr:?}");
        };
        assert!(
            matches!(labeled.as_ref(), Expr::LabeledAction(name, _) if name.as_ref() == "lbl"),
            "got {labeled:?}"
        );
    }

    #[test]
    fn label_with_parameters_is_a_label() {
        let expr = parse_expr("lbl(i, j) :: x' = 3").unwrap();
        assert!(
            matches!(&expr, Expr::LabeledAction(name, _) if name.as_ref() == "lbl"),
            "got {expr:?}"
        );
    }

    #[test]
    fn operator_call_is_not_taken_for_a_label() {
        let expr = parse_expr("f(i, j) = 1").unwrap();
        assert!(matches!(&expr, Expr::Eq(..)), "got {expr:?}");
    }

    fn conjuncts(e: &Expr) -> usize {
        match e {
            Expr::And(l, r) => conjuncts(l) + conjuncts(r),
            _ => 1,
        }
    }

    #[test]
    fn an_inlined_call_does_not_capture_a_call_site_name() {
        let spec = parse(
            "Pair(a, b) == <<a, b>>\nApply(F(_), v) == F(v)\n\
             P == \\E b \\in {7} : Pair(b, 1)\nQ == \\E v \\in {5} : Apply(LAMBDA a : a < v, 3)",
        )
        .unwrap();
        let mentions = |name: &str, needle: &str| {
            format!("{:?}", spec.definitions.get(name).unwrap().1).contains(needle)
        };
        assert!(
            mentions("P", "b$0"),
            "the parameter b is renamed away from the argument b"
        );
        assert!(
            mentions("Q", "v$$"),
            "the parameter v is renamed away from the LAMBDA's v"
        );
    }

    #[test]
    fn implication_binds_looser_than_junctions_and_equivalence() {
        assert!(matches!(
            parse_expr(r"TRUE \/ TRUE => FALSE").unwrap(),
            Expr::Implies(l, _) if matches!(*l, Expr::Or(_, _))
        ));
        assert!(matches!(
            parse_expr(r"/\ FALSE => TRUE /\ FALSE").unwrap(),
            Expr::Implies(_, r) if matches!(*r, Expr::And(_, _))
        ));
        assert!(matches!(
            parse_expr("FALSE => TRUE <=> FALSE").unwrap(),
            Expr::Implies(_, r) if matches!(*r, Expr::Equiv(_, _))
        ));
        assert!(matches!(
            parse_expr("TRUE <=> TRUE => FALSE").unwrap(),
            Expr::Implies(l, _) if matches!(*l, Expr::Equiv(_, _))
        ));
    }

    #[test]
    fn leads_to_in_an_item_stays_in_the_item() {
        let input = r"/\ A
/\ P ~> Q";
        let Expr::And(_, item) = parse_expr(input).unwrap() else {
            panic!("expected a two-item list");
        };
        assert!(matches!(item.as_ref(), Expr::LeadsTo(_, _)));
    }

    #[test]
    fn implication_at_the_bullet_takes_the_whole_list() {
        let input = r"/\ x > 10
/\ x < 20
=> x = 42";
        let Expr::Implies(list, _) = parse_expr(input).unwrap() else {
            panic!("expected the list to be the antecedent");
        };
        assert_eq!(conjuncts(&list), 2);
        let input = r"\/ x > 10
\/ x < 0
<=> x = 42";
        assert!(
            matches!(parse_expr(input).unwrap(), Expr::Equiv(list, _) if disjuncts(&list) == 2)
        );
    }

    #[test]
    fn implication_right_of_the_bullet_continues_the_item() {
        let input = r"/\ x > 1
/\ x < 0
     => x = 42";
        let expr = parse_expr(input).unwrap();
        let Expr::And(_, last) = &expr else {
            panic!("expected a two-item list, got {expr:?}");
        };
        assert!(matches!(last.as_ref(), Expr::Implies(_, _)));
    }

    #[test]
    fn implication_at_an_inner_bullet_takes_the_inner_list() {
        let inner = r"/\ x < 5
/\ \/ x < 5
   \/ x > 10
   => x = 42";
        let Expr::And(_, item) = parse_expr(inner).unwrap() else {
            panic!("expected a two-item outer list");
        };
        assert!(matches!(item.as_ref(), Expr::Implies(list, _) if disjuncts(list) == 2));
        let outer = r"/\ x < 5
/\ \/ x < 5
   \/ x > 10
=> x = 42";
        let Expr::Implies(list, _) = parse_expr(outer).unwrap() else {
            panic!("expected the outer list to be the antecedent");
        };
        assert_eq!(conjuncts(&list), 2);
    }

    #[test]
    fn implication_at_the_bullet_ends_a_quantifier_body_in_an_item() {
        let input = r"\A i \in S :
  /\ i > 10
  /\ x < 20
  => x = 42";
        let Expr::Forall(_, _, body) = parse_expr(input).unwrap() else {
            panic!("expected a quantifier");
        };
        assert!(matches!(body.as_ref(), Expr::Implies(list, _) if conjuncts(list) == 2));
        let input = r"/\ x > 5
/\ \A i \in S : i > 0
=> x = 42";
        assert!(
            matches!(parse_expr(input).unwrap(), Expr::Implies(list, _) if conjuncts(&list) == 2)
        );
    }

    #[test]
    fn disjunct_right_of_the_bullet_continues_the_item() {
        let input = r"\/ x' = 1 \/ x' = 2
      \/ x' = 3
\/ x' = 4";
        assert_eq!(disjuncts(&parse_expr(input).unwrap()), 4);
    }

    const RELATIONS: [&str; 26] = [
        "=",
        "#",
        "<",
        ">",
        "<=",
        ">=",
        r"\in",
        r"\notin",
        r"\subseteq",
        r"\subset",
        r"\supseteq",
        r"\supset",
        r"\sqsubseteq",
        r"\prec",
        r"\preceq",
        r"\succ",
        r"\succeq",
        r"\sim",
        r"\approx",
        r"\cong",
        "|-",
        "-|",
        "|=",
        "=|",
        "::=",
        ":=",
    ];

    const LAYOUTS: [&str; 7] = [
        "@",
        r"/\ @",
        "/\\ p\n/\\ @",
        "/\\ p\n/\\ \\/ q\n   \\/ @\n/\\ s",
        "( /\\ p\n  /\\ @ )",
        "( \\/ @\n  \\/ p )",
        "{ y \\in S : /\\ p\n            /\\ @ }",
    ];

    #[test]
    fn a_chain_of_two_relations_is_a_precedence_conflict_in_every_layout() {
        for first in RELATIONS {
            for second in RELATIONS {
                for layout in LAYOUTS {
                    let on_one_line = layout.replace('@', &format!("a {first} b {second} c"));
                    let indent = " ".repeat(20);
                    let continued =
                        layout.replace('@', &format!("a {first} b\n{indent}{second} c"));
                    for source in [on_one_line, continued] {
                        let Err(error) = parse_expr(&source) else {
                            panic!("{source} is accepted");
                        };
                        assert_eq!(
                            error.message,
                            format!(
                                "precedence conflict between `{first}` and `{second}`: parenthesize"
                            ),
                            "{source}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn a_relation_takes_a_whole_negation_as_its_right_operand() {
        for layout in ["a = ~b = c", "/\\ a = ~b = c", "/\\ a = ~b\n      = c"] {
            let Expr::Eq(left, right) = parse_expr(layout).unwrap() else {
                panic!("{layout}: expected a = (~(b = c))");
            };
            assert!(matches!(left.as_ref(), Expr::Var(_)), "{layout}: {left:?}");
            let Expr::Not(negated) = right.as_ref() else {
                panic!("{layout}: expected a negation, got {right:?}");
            };
            assert!(matches!(negated.as_ref(), Expr::Eq(..)), "{negated:?}");
        }
    }

    #[test]
    fn an_item_that_stops_before_an_operator_is_an_error_at_the_operator() {
        for operator in ["$", "|"] {
            for source in [
                format!("/\\ x {operator} y"),
                format!("/\\ p\n/\\ x {operator} y"),
                format!("/\\ p\n/\\ x\n   {operator} y"),
                format!("( \\/ p\n  \\/ x {operator} y )"),
            ] {
                let error = parse_expr(&source).unwrap_err();
                assert_eq!(
                    error.message,
                    format!("unexpected `{operator}`"),
                    "{source}"
                );
                assert_eq!(
                    error.expected.as_deref(),
                    Some("the end of the junction list item"),
                    "{source}"
                );
            }
        }
    }

    #[test]
    fn deeply_nested_lists_and_parentheses_do_not_overflow_the_stack() {
        let lists = format!("{}TRUE", r"/\ \/ ".repeat(500));
        assert!(parse_expr(&lists).is_ok());
        let parentheses = format!("{}TRUE{}", "(".repeat(1000), ")".repeat(1000));
        assert!(parse_expr(&parentheses).is_ok());
    }

    /// The tree is leaked: dropping one this deep recurses, which the 2 MiB stack
    /// of a test thread does not hold in a debug build, and only parsing is tested.
    fn parses_without_dropping(source: &str) -> bool {
        parse_expr(source).map(std::mem::forget).is_ok()
    }

    #[test]
    fn long_chains_of_each_prefix_operator_do_not_overflow_the_stack() {
        for operator in [
            "~", "- ", "[]", "<>", "ENABLED ", "SUBSET ", "UNION ", "DOMAIN ",
        ] {
            let chain = format!("{}x", operator.repeat(20_000));
            assert!(parses_without_dropping(&chain), "{operator}");
        }
        let mixed = format!("{}x", "~[]<>ENABLED ".repeat(5_000));
        assert!(parses_without_dropping(&mixed));
    }

    fn parse_error_at(source: &str) -> (String, usize) {
        let error = parse_expr(source).expect_err(source);
        let start = error.span.expect("a span").start;
        (error.message, start as usize)
    }

    #[test]
    fn a_junction_list_item_without_an_expression_is_reported_at_its_bullet() {
        for (source, bullet) in [
            ("/\\ a\n/\\\nQ == b", 5),
            ("/\\ a\n/\\\n   Q == b", 5),
            ("/\\ a\n/\\", 5),
            ("/\\\n/\\ b", 0),
            ("/\\ a\n/\\\n/\\ b", 5),
            ("( /\\ a\n  /\\ )", 9),
            ("IF /\\ a\n   /\\ THEN b ELSE c", 11),
            ("LET k == /\\ IN k", 9),
        ] {
            assert_eq!(
                parse_error_at(source),
                (
                    "the junction list item of this bullet is empty".to_string(),
                    bullet
                ),
                "{source}"
            );
        }
        assert_eq!(
            parse_error_at("/\\ \\in a"),
            ("unexpected `\\in`".to_string(), 3)
        );
        assert!(parse_expr("/\\ a\n/\\\n   b").is_ok());
        assert!(parse_expr("/\\ a\n/\\\n   /\\ b").is_ok());
    }

    #[test]
    fn a_bang_at_or_left_of_the_bullet_is_a_column_error() {
        for (source, bang) in [
            ("/\\ b\n/\\ I\n!Q(a)", 10),
            ("  /\\ I\n !Q(a)", 8),
            ("/\\ I\n!Q", 5),
        ] {
            assert_eq!(
                parse_error_at(source),
                (
                    "`!` is not indented past the bullet of the junction list item it belongs to"
                        .to_string(),
                    bang
                ),
                "{source}"
            );
        }
        assert!(parse_expr("/\\ b\n/\\ I\n   !Q(a)").is_ok());
    }

    /// `\land` and `\lor` join two expressions and never start an item, so at the
    /// column of the bullets they apply to the whole list, as any other operator.
    #[test]
    fn keyword_junctions_are_infix_only() {
        for (source, meaning) in [
            ("/\\ a\n\\land b\n= c", "(/\\ a) /\\ (b = c)"),
            ("/\\ a\n/\\ b\n\\land c => d", "((a /\\ b) /\\ c) => d"),
            ("\\/ a\n\\/ b\n\\lor c = d", "(a \\/ b) \\/ (c = d)"),
            ("/\\ a\n/\\ b\n\\lor c", "(a /\\ b) \\/ c"),
            ("/\\ a\n   \\land b\n/\\ c", "(a /\\ b) /\\ c"),
            ("a \\land b = c", "a /\\ (b = c)"),
            ("\\land(a, b)", "a /\\ b"),
            ("/\\ \\lor(a, b)\n/\\ c", "(a \\/ b) /\\ c"),
        ] {
            assert_eq!(
                format!("{:?}", parse_expr(source).expect(source)),
                format!("{:?}", parse_expr(meaning).expect(meaning)),
                "{source}"
            );
        }
    }

    #[test]
    fn unicode_junctions_are_bullets_as_the_ascii_ones() {
        for (source, meaning) in [
            ("∧ a\n∧ b\n= c", "(a /\\ b) = c"),
            ("/\\ a\n∧ b\n= c", "(a /\\ b) = c"),
            ("∨ a\n\\/ b\n= c", "(a \\/ b) = c"),
        ] {
            assert_eq!(
                format!("{:?}", parse_expr(source).expect(source)),
                format!("{:?}", parse_expr(meaning).expect(meaning)),
                "{source}"
            );
        }
    }

    #[test]
    fn a_junction_list_does_not_start_with_a_keyword_junction() {
        for (source, message, at) in [
            ("\\land a\n\\land b", "unexpected `\\land`", 0),
            ("(\\lor a)", "unexpected `\\lor`", 1),
            ("a = \\land b", "unexpected `\\land`", 4),
            ("/\\ \\lor a", "unexpected `\\lor`", 3),
        ] {
            assert_eq!(
                parse_error_at(source),
                (message.to_string(), at),
                "{source}"
            );
        }
    }

    #[test]
    fn first_label_of_a_list_labels_its_item() {
        let Expr::Or(first, second) = parse_expr("\\/ l1 :: a\n\\/ l2 :: b").unwrap() else {
            panic!("expected a two-item list");
        };
        for (item, label) in [(first, "l1"), (second, "l2")] {
            assert!(
                matches!(item.as_ref(), Expr::LabeledAction(name, _) if name.as_ref() == label),
                "got {item:?}"
            );
        }
    }

    #[test]
    fn parse_inline_disjunctions_in_bulleted_list() {
        let input = r#"
            VARIABLES x

            Init == x = 0

            A == x' = 1
            B == x' = 2
            C == x' = 3
            D == x' = 4
            E == x' = 5

            Next ==
                \/ A \/ B \/ C
                \/ D
                \/ E
        "#;
        let spec = parse(input).unwrap();
        assert!(spec.next.is_some());
    }

    #[test]
    fn variables_declared_over_several_statements_are_all_declared() {
        let spec =
            parse("VARIABLES x\nVARIABLE y\nCONSTANT N\nCONSTANTS M\nInit == x = y").unwrap();
        assert_eq!(spec.vars, [Arc::from("x"), Arc::from("y")]);
        assert_eq!(spec.constants, [Arc::from("N"), Arc::from("M")]);
    }

    #[test]
    fn a_name_declared_again_with_the_same_kind_is_declared_once_with_a_warning() {
        let (spec, warnings) =
            parse_with_warnings("VARIABLES x\nVARIABLE x, y\nCONSTANT N, N\nInit == x = y")
                .unwrap();
        assert_eq!(spec.vars, [Arc::from("x"), Arc::from("y")]);
        assert_eq!(spec.constants, [Arc::from("N")]);
        assert_eq!(warnings.len(), 2, "{warnings:?}");
    }

    #[test]
    fn a_name_declared_as_both_constant_and_variable_is_an_error() {
        let Err(error) = parse("CONSTANT x\nVARIABLE x\nInit == x = 0") else {
            panic!("a name declared as a constant and a variable should not parse");
        };
        assert!(error.message.contains("both"), "{}", error.message);
    }

    fn unparsed(input: &str, name: &str) -> (Spec, crate::ast::UnparsedDefinition) {
        let (spec, warnings) = parse_with_warnings(input).expect("the module parses");
        let unparsed = spec
            .unparsed_definition(name)
            .cloned()
            .unwrap_or_else(|| panic!("`{name}` should be recorded as unparsed: {warnings:?}"));
        assert!(
            warnings.iter().any(|w| w.value.contains("failed to parse")),
            "{warnings:?}"
        );
        (spec, unparsed)
    }

    #[test]
    fn a_definition_whose_body_does_not_parse_stays_defined_with_its_parse_error() {
        let (spec, bad) = unparsed("VARIABLE x\nBad == [a |-> ]\nInit == x = 0", "Bad");
        assert_eq!((bad.line, bad.column), (2, 15));
        assert!(bad.message.contains("unexpected `]`"), "{}", bad.message);
        assert!(spec.init.is_some(), "the next definition still parses");
    }

    #[test]
    fn a_parameterized_definition_that_does_not_parse_keeps_its_parameters() {
        let (spec, _) = unparsed("VARIABLE x\nBad(a, b) == [a |-> ]\nInit == x = 0", "Bad");
        let (params, _) = spec.definitions.get("Bad").expect("Bad stays defined");
        assert_eq!(params, &[Arc::from("a"), Arc::from("b")]);
    }

    #[test]
    fn an_init_that_does_not_parse_is_the_init_and_fails_when_used() {
        let (spec, _) = unparsed("VARIABLE x\nInit == x = [a |-> ]\nNext == x' = x", "Init");
        assert!(
            matches!(spec.init, Some(Expr::Unparsed(_))),
            "{:?}",
            spec.init
        );
    }

    #[test]
    fn a_proof_assume_is_not_a_module_assume() {
        let spec = parse(
            "VARIABLE x\nInit == x = 0\nTHEOREM Lem == ASSUME NEW S, NEW y \\in S PROVE y \\in S\n  <1>1. ASSUME NEW z PROVE z = z\n    OBVIOUS\n  <1>2. QED BY <1>1\nASSUME TRUE\nNext == x' = x",
        )
        .expect("the proofs are skipped");
        assert_eq!(spec.assumes.len(), 1);
        assert!(spec.init.is_some() && spec.next.is_some());
    }

    #[test]
    fn definitions_indented_right_of_a_failed_one_are_kept() {
        let (spec, _) = unparsed(
            "VARIABLE x\n  Bad == [a |-> ]\n    Init == x = 0\n    Next == x' = 1 - x",
            "Bad",
        );
        assert!(matches!(spec.init, Some(Expr::Eq(_, _))), "{:?}", spec.init);
        assert!(spec.next.is_some());
    }

    #[test]
    fn a_failed_instance_definition_does_not_become_an_unnamed_instance() {
        let (spec, _) = unparsed(
            "VARIABLE x\nM == INSTANCE Foo WITH p <- [a |-> ]\nInit == x = 0",
            "M",
        );
        assert!(spec.instances.is_empty(), "{:?}", spec.instances);
        let (spec, _) = unparsed("VARIABLE x\nM(a,) == INSTANCE Foo\nInit == x = 0", "M");
        assert!(spec.instances.is_empty(), "{:?}", spec.instances);
        assert!(spec.init.is_some());
    }

    #[test]
    fn an_invariant_that_does_not_parse_is_still_an_invariant() {
        let (spec, _) = unparsed("VARIABLE x\nInvBad == x = ]\nInit == x = 0", "InvBad");
        assert_eq!(spec.invariant_names, vec![Some(Arc::from("InvBad"))]);
        assert!(matches!(spec.invariants.as_slice(), [Expr::Unparsed(_)]));
    }

    #[test]
    fn a_spec_that_does_not_parse_adds_no_temporal_parts() {
        let (spec, _) = unparsed(
            "VARIABLE x\nHelperSpec == x \\in {0, 1} /\\ ]\nInit == x = 0",
            "HelperSpec",
        );
        assert!(spec.liveness_properties.is_empty() && spec.fairness.is_empty());
    }

    #[test]
    fn a_module_assume_ends_a_body_even_when_a_proof_follows() {
        let spec = parse(
            "CONSTANT N\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % N\nASSUME N \\in Nat \\ {0, 1, 2, 3}\nUSE DEF Init",
        )
        .expect("the spec parses");
        assert!(matches!(spec.next, Some(Expr::Eq(_, _))), "{:?}", spec.next);
        assert_eq!(spec.assumes.len(), 1);
    }

    #[test]
    fn a_theorem_name_is_a_definition_but_not_an_invariant() {
        let spec = parse(
            "VARIABLE x\nInit == x = 0\nLEMMA TypeOKInductive == ASSUME NEW y \\in {0, 1} PROVE y \\in {0, 1}\nTHEOREM InvT == x = x\nNext == x' = x",
        )
        .expect("the spec parses");
        assert!(!spec.definitions.contains_key("TypeOKInductive"));
        assert!(spec.definitions.contains_key("InvT"));
        assert!(spec.invariants.is_empty());
        assert!(spec.next.is_some());
    }

    #[test]
    fn a_theorem_that_does_not_parse_keeps_the_division_warning() {
        let (_, warnings) = parse_with_warnings(
            "VARIABLE x\nInit == x = 0\nTHEOREM T == x / 2 = 0 /\\ (Init => \\EE y : y = x)\nHalf == x / 2\nNext == x' = x",
        )
        .expect("the spec parses");
        assert!(
            warnings
                .iter()
                .any(|w| w.value.contains("integer division")),
            "{warnings:?}"
        );
    }

    #[test]
    fn a_proof_define_or_let_is_not_a_definition() {
        let spec = parse(
            "VARIABLE x\nInit == x = 0\nTHEOREM T == LET InvL == x = 7 IN InvL\n<1> DEFINE InvX == x = 5\n           TypeOKY == x = 6\n<1>1. LET InvZ == x = 8 IN InvZ\n  OBVIOUS\n<1> QED BY DEF Init\nNext == x' = x",
        )
        .expect("the proof is skipped");
        for name in ["InvL", "InvX", "TypeOKY", "InvZ"] {
            assert!(!spec.definitions.contains_key(name), "{name}");
        }
        assert!(spec.invariants.is_empty());
        assert!(spec.next.is_some());
    }

    #[test]
    fn text_after_a_definition_that_is_not_a_unit_is_an_error() {
        for junk in ["InvSmall = x <= 1", "this is junk text", "a ^+ == a"] {
            let input = format!("VARIABLE x\nInit == x = 0\nMax == 3\n{junk}\nInv == x <= 2");
            let Err(error) = parse(&input) else {
                panic!("`{junk}` after a definition must not parse");
            };
            let (line, _) = crate::source::Source::new("t", input.as_str())
                .line_col(error.span.map_or(0, |s| s.start));
            assert_eq!(line, 4, "{junk}: {}", error.message);
        }
    }

    #[test]
    fn a_recursive_declaration_inside_a_failed_let_stays_inside_it() {
        let (spec, _) = unparsed(
            "VARIABLE x\nb(n) == n\nBad == LET RECURSIVE b(_)\n           b(n) == ]\n       IN b(1)\nInit == x = b(0)",
            "Bad",
        );
        let (_, body) = spec.definitions.get("b").expect("b stays defined");
        assert!(matches!(body.as_ref(), Expr::Var(_)), "{body:?}");
        assert!(spec.init.is_some());
    }

    #[test]
    fn an_infix_operator_of_a_let_is_declared_and_defined_once() {
        for (definitions, error) in [
            (
                "RECURSIVE _ ++ _ c == 1",
                "symbol ++ declared in RECURSIVE statement but not defined",
            ),
            (
                "RECURSIVE _ \\oplus _, _ \\oplus _ a \\oplus b == a",
                "multiple declarations or definitions for symbol \\oplus",
            ),
            (
                "a ++ b == a c ++ d == d",
                "operator ++ already defined or declared",
            ),
        ] {
            let (_, bad) = unparsed(
                &format!("VARIABLE x\nBad == LET {definitions} IN 1\nInit == x = 0"),
                "Bad",
            );
            assert!(bad.message.contains(error), "{}", bad.message);
        }
    }

    #[test]
    fn a_malformed_parameter_list_keeps_its_names_and_is_not_the_init() {
        let (spec, _) = unparsed("VARIABLE x\nInit(a b) == x = ]\nNext == x' = x", "Init");
        assert!(spec.init.is_none());
        let (params, _) = spec
            .definitions
            .get("Init")
            .expect("Init(a b) stays defined");
        assert_eq!(params, &[Arc::from("a"), Arc::from("b")]);
    }

    #[test]
    fn a_stray_separator_after_a_body_does_not_fail_the_definition() {
        let spec = parse("VARIABLE x\nInit == x = 0\nNext == x' = 1 - x ;\nInv == x \\in {0, 1}")
            .expect("the spec parses");
        assert!(matches!(spec.next, Some(Expr::Eq(_, _))), "{:?}", spec.next);
    }

    #[test]
    fn an_infix_definition_whose_body_does_not_parse_is_recorded_under_its_symbol() {
        let (_, bad) = unparsed("VARIABLE x\na \\o b == ]\nInit == x = 0", "\\o");
        assert_eq!(bad.line, 2);
    }

    #[test]
    fn a_spec_definition_whose_body_does_not_parse_is_recorded() {
        let (spec, _) = unparsed(
            "VARIABLE x\nInit == x = 0\nSpec == Init /\\ )\nNext == x' = x",
            "Spec",
        );
        assert!(spec.next.is_some());
    }

    #[test]
    fn a_body_that_stops_before_the_next_definition_is_recorded() {
        let (spec, bad) = unparsed("VARIABLE x\nBad == x ] 1\nInit == x = 0", "Bad");
        assert_eq!((bad.line, bad.column), (2, 10));
        assert!(spec.init.is_some());
    }

    #[test]
    fn a_function_definition_that_does_not_parse_is_recorded_as_unparsed() {
        let (spec, f) = unparsed("VARIABLE x\nf[n \\in ] == n\nInit == x = f[1]", "f");
        assert_eq!((f.line, f.column), (2, 9));
        assert!(spec.init.is_some());
    }

    #[test]
    fn the_column_counts_characters() {
        let (_, bad) = unparsed("VARIABLE x\nBad == \"é\" = [a |-> ]\nInit == x = 0", "Bad");
        assert_eq!((bad.line, bad.column), (2, 21));
    }

    #[test]
    fn a_let_definition_in_a_failed_body_does_not_replace_a_top_level_one() {
        let (spec, _) = unparsed(
            "VARIABLE x\nb == 100\nBad == LET a == ]\n           b == 2\n           c == 3\n       IN a + b\nInit == x = b",
            "Bad",
        );
        let (_, b) = spec.definitions.get("b").expect("b stays defined");
        assert!(
            matches!(b.as_ref(), Expr::Lit(crate::ast::Value::Int(100))),
            "{b:?}"
        );
        assert!(!spec.definitions.contains_key("c"));
        assert!(spec.init.is_some());
    }

    #[test]
    fn an_empty_body_does_not_take_the_next_definition_with_it() {
        let (spec, bad) = unparsed("VARIABLE x\nBad ==\nInit == x = 0\nNext == x' = x", "Bad");
        assert_eq!(bad.line, 3);
        assert!(spec.init.is_some() && spec.next.is_some());
    }

    #[test]
    fn a_parameterized_spec_named_operator_keeps_its_parameters() {
        let spec = parse("VARIABLE x\nMySpec(a) == a + 1\nInit == x = MySpec(1)").unwrap();
        let (params, _) = spec.definitions.get("MySpec").expect("MySpec is defined");
        assert_eq!(params, &[Arc::from("a")]);
    }

    #[test]
    fn a_theorem_does_not_swallow_the_unit_after_it() {
        let spec =
            parse("VARIABLE x\nTHEOREM x = x\nASSUME TRUE\nINSTANCE Naturals\nInit == x = 0")
                .unwrap();
        assert_eq!(spec.assumes.len(), 1);
        assert_eq!(spec.instances.len(), 1);
    }

    #[test]
    fn a_separator_mentioning_module_does_not_open_one() {
        let spec = parse("---- MODULE M ----\nVARIABLE x\n---- (* helpers used by MODULE M *) ----\nInit == x = 0\n====\nnot TLA+\n")
            .expect("text after ==== is ignored");
        assert!(spec.init.is_some());
    }

    #[test]
    fn a_top_level_name_without_a_definition_header_is_an_error() {
        let Err(error) = parse("VARIABLE x\nthis is not a definition\nInit == x = 0") else {
            panic!("text that is not a definition must not parse");
        };
        assert!(error.message.contains("unexpected"), "{}", error.message);
    }

    #[test]
    fn text_after_the_end_of_the_module_is_ignored() {
        let spec = parse("---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\nnot TLA+ at all\n")
            .expect("text after ==== is not part of the module");
        assert!(spec.next.is_some());
        assert!(
            spec.definitions
                .values()
                .all(|(_, body)| !matches!(body.as_ref(), Expr::Unparsed(_)))
        );
    }

    #[test]
    fn modules_nest_up_to_a_limit() {
        let nested = |depth: usize| {
            let opened: String = (0..depth)
                .map(|level| format!("---- MODULE N{level} ----\nD{level} == {level}\n"))
                .collect();
            let closed = "====\n".repeat(depth);
            parse(&format!("---- MODULE Root ----\n{opened}{closed}====\n"))
        };
        assert!(nested(256).is_ok());
        let error = nested(257).unwrap_err().to_string();
        assert!(error.contains("nested in more than 256 modules"), "{error}");
    }

    #[test]
    fn a_nested_module_does_not_end_the_enclosing_one() {
        let spec = parse("---- MODULE Outer ----\nVARIABLE x\n---- MODULE Inner ----\nA == 1\n====\nInit == x = 0\n====\ntrailing\n")
            .expect("the outer module continues after the inner one");
        assert!(spec.init.is_some());
    }

    #[test]
    fn parse_spec_definition_stored() {
        let input = r#"
            VARIABLES x

            Init == x = 0

            Next == x' = x + 1

            vars == <<x>>

            Spec == Init /\ [][Next]_vars
        "#;
        let spec = parse(input).unwrap();
        assert!(
            spec.definitions.contains_key("Spec"),
            "Spec definition should be stored in definitions"
        );
    }

    #[test]
    fn negation_binds_looser_than_in() {
        let expr = parse_expr("~state \\in {\"bar\", \"baz\"}").unwrap();
        if let Expr::Not(inner) = expr {
            assert!(
                matches!(*inner, Expr::In(_, _)),
                "~state \\in S should parse as ~(state \\in S), got {:?}",
                inner
            );
        } else {
            panic!("expected Not at top level");
        }
    }

    #[test]
    fn negation_binds_looser_than_eq() {
        let expr = parse_expr("~x = y").unwrap();
        if let Expr::Not(inner) = expr {
            assert!(
                matches!(*inner, Expr::Eq(_, _)),
                "~x = y should parse as ~(x = y), got {:?}",
                inner
            );
        } else {
            panic!("expected Not at top level");
        }
    }

    #[test]
    fn parse_spec_counter() {
        let input = r#"
            VARIABLES count

            Init == count = 0

            Next == count' = count + 1 /\ count < 3

            Inv == count <= 3
        "#;
        let spec = parse(input).unwrap();
        assert_eq!(spec.vars.len(), 1);
        assert_eq!(spec.vars[0].as_ref(), "count");
        assert_eq!(spec.invariants.len(), 1);
    }
}
