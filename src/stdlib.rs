use std::collections::BTreeSet;
use std::sync::Arc;

use crate::ast::{Env, IntDomain, Value};

pub fn load_builtins(env: &mut Env) {
    let boolean: BTreeSet<Value> = [Value::Bool(false), Value::Bool(true)]
        .into_iter()
        .collect();
    env.insert(Arc::from("BOOLEAN"), Value::set(boolean));
    env.insert(Arc::from("STRING"), Value::IntSet(IntDomain::String));
}

pub fn is_stdlib_module(name: &str) -> bool {
    matches!(
        name,
        "Naturals" | "Integers" | "Sequences" | "FiniteSets" | "TLC" | "Bags" | "Bits"
    )
}

/// The standard modules that the standard module `name` extends or instances, which
/// are modules of a spec that uses `name`.
pub(crate) fn modules_used_by(name: &str) -> &'static [&'static str] {
    match name {
        "Integers" | "Sequences" | "Bags" => &["Naturals"],
        "FiniteSets" => &["Naturals", "Sequences"],
        "TLC" => &["Naturals", "Sequences", "FiniteSets"],
        _ => &[],
    }
}

/// The standard module that defines the operator `name` a cfg may replace, `None`
/// for a name none of them defines.
pub(crate) fn defining_module(name: &str) -> Option<&'static str> {
    match name {
        "Nat" => Some("Naturals"),
        "Int" => Some("Integers"),
        "Cardinality" | "IsFiniteSet" => Some("FiniteSets"),
        "Len" | "Head" | "Tail" | "Append" | "SubSeq" | "SelectSeq" | "Seq" => Some("Sequences"),
        "Print" | "PrintT" | "Assert" | "JavaTime" | "SystemTime" | "Permutations" | "SortSeq"
        | "ToString" | "RandomElement" | "TLCGet" | "TLCSet" | "Any" | "TLCEval" => Some("TLC"),
        "IsABag" | "BagToSet" | "SetToBag" | "BagIn" | "EmptyBag" | "BagUnion" | "SubBag"
        | "BagOfAll" | "BagCardinality" | "CopiesIn" => Some("Bags"),
        _ => None,
    }
}

/// The operators of the standard module `module` that the parser reads as ordinary names.
pub(crate) fn plain_operators(module: &str) -> &'static [&'static str] {
    match module {
        "Bits" => &[
            "BitAnd",
            "BitOr",
            "BitXor",
            "BitNot",
            "ShiftLeft",
            "LeftShift",
            "ShiftRight",
            "RightShift",
        ],
        _ => &[],
    }
}

/// The module whose definition of `name` the standard module `module` gives to a
/// module that extends it: `Integers` extends `Naturals`, and the others import
/// what they use with a `LOCAL INSTANCE`.
pub(crate) fn definition_seen_through(module: &str, name: &str) -> Option<&'static str> {
    defining_module(name)
        .filter(|writer| *writer == module || (*writer == "Naturals" && module == "Integers"))
}

/// Why `module` cannot use an operator of a standard module that it uses, if no module it imports
/// gives it, as `is_imported` tells.
pub(crate) fn unimported_operator(
    module: &crate::ast::Spec,
    mut is_imported: impl FnMut(&str) -> bool,
) -> Option<String> {
    let name = crate::parser::standard_names()
        .find(|name| module.uses_standard(name) && !is_imported(name))?;
    let writer = defining_module(name)?;
    Some(format!(
        "Unknown operator `{name}`: it is defined in the standard module {writer}, which is not imported (add {writer} to EXTENDS)"
    ))
}
