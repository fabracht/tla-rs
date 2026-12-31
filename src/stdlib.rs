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

/// The text of the standard modules in tla2tools.jar that tla-rs implements natively, without
/// its comments.
pub(crate) const STANDARD_SOURCES: [(&str, &str); 6] = [
    ("Naturals", include_str!("standard_modules/Naturals.tla")),
    ("Integers", include_str!("standard_modules/Integers.tla")),
    ("Sequences", include_str!("standard_modules/Sequences.tla")),
    (
        "FiniteSets",
        include_str!("standard_modules/FiniteSets.tla"),
    ),
    ("TLC", include_str!("standard_modules/TLC.tla")),
    ("Bags", include_str!("standard_modules/Bags.tla")),
];

/// The definitions of these modules that earlier releases of TLC, or the modules of the book
/// "Specifying Systems", write in another way.
pub(crate) const EARLIER_DEFINITIONS: [(&str, &str); 5] = [
    ("Naturals", "a-b == {a, b}\na*b == {a, b}"),
    (
        "Naturals",
        include_str!("standard_modules/book/Naturals.tla"),
    ),
    (
        "Integers",
        include_str!("standard_modules/book/Integers.tla"),
    ),
    ("Bags", include_str!("standard_modules/book/Bags.tla")),
    ("Sequences", "Tail(s) == [i \\in 1..(Len(s)-1) |-> s[i+1]]"),
];

/// The modules of the book "Specifying Systems" that define the numbers for its `Naturals` and
/// `Integers`. They are user modules: only a `Naturals` or `Integers` that uses exactly these is
/// the standard one.
pub(crate) const BOOK_SOURCES: [(&str, &str); 2] = [
    (
        "ProtoReals",
        include_str!("standard_modules/book/ProtoReals.tla"),
    ),
    ("Peano", include_str!("standard_modules/book/Peano.tla")),
];

/// Whether `name` is a module whose operators are native, all or, for a [`native_part`], some.
/// A file next to the specification can take the place of the module
/// ([`crate::modules::ModuleRegistry::is_standard`]).
pub fn is_stdlib_module(name: &str) -> bool {
    matches!(
        base_module(name),
        "Naturals" | "Integers" | "Sequences" | "FiniteSets" | "TLC" | "Bags" | "Bits"
    )
}

const NATIVE_PART: &str = " defining ";

/// The name of the part of the standard module `module` that defines only `operators`. A file
/// that takes the place of `module` extends it for the definitions that it writes as `module`
/// does.
pub(crate) fn native_part(module: &str, operators: &BTreeSet<Arc<str>>) -> Arc<str> {
    let operators: Vec<&str> = operators.iter().map(AsRef::as_ref).collect();
    format!("{module}{NATIVE_PART}{}", operators.join(" ")).into()
}

/// The standard module that `name` is, or is a [`native_part`] of.
pub(crate) fn base_module(name: &str) -> &str {
    name.split_once(NATIVE_PART)
        .map_or(name, |(module, _)| module)
}

/// Whether `name` is that of a [`native_part`], which no module writes.
pub(crate) fn is_native_part(name: &str) -> bool {
    base_module(name) != name
}

/// Whether importing the standard module `module` gives the operator with the key `operator`
/// that the standard module `writer` defines.
pub(crate) fn gives(module: &str, writer: &str, operator: &str) -> bool {
    let (module, operators) = match module.split_once(NATIVE_PART) {
        Some((module, operators)) => (module, Some(operators)),
        None => (module, None),
    };
    (writer == module || (writer == "Naturals" && module == "Integers"))
        && operators.is_none_or(|given| given.split(' ').any(|defined| defined == operator))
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
    defining_module(name).filter(|writer| gives(module, writer, name))
}

/// An operator of a standard module that `module` uses and that no module it imports gives it, as
/// `is_imported` tells.
pub(crate) fn unimported_operator(
    module: &crate::ast::Spec,
    mut is_imported: impl FnMut(&str) -> bool,
) -> Option<&'static str> {
    crate::parser::standard_names().find(|name| module.uses_standard(name) && !is_imported(name))
}

/// Why `name` cannot be used, an [`unimported_operator`] of the standard module `writer`.
pub(crate) fn not_imported(name: &str, writer: &str) -> String {
    format!(
        "Unknown operator `{name}`: it is defined in the standard module {writer}, which is not imported (add {writer} to EXTENDS)"
    )
}
