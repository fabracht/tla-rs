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

/// The module whose definition of `name` the standard module `module` gives to a
/// module that extends it: `Integers` extends `Naturals`, and the others import
/// what they use with a `LOCAL INSTANCE`.
pub(crate) fn definition_seen_through(module: &str, name: &str) -> Option<&'static str> {
    defining_module(name)
        .filter(|writer| *writer == module || (*writer == "Naturals" && module == "Integers"))
}

pub fn load_module(name: &str, env: &mut Env) {
    match name {
        "Naturals" => load_naturals(env),
        "Integers" => load_integers(env),
        "Sequences" => load_sequences(env),
        "FiniteSets" => load_finitesets(env),
        "TLC" => load_tlc(env),
        "Bags" => load_bags(env),
        "Bits" => {}
        _ => {}
    }
}

fn load_naturals(env: &mut Env) {
    env.insert(Arc::from("Nat"), Value::IntSet(IntDomain::Nat));
}

fn load_integers(env: &mut Env) {
    load_naturals(env);
    env.insert(Arc::from("Int"), Value::IntSet(IntDomain::Int));
}

fn load_sequences(_env: &mut Env) {}

fn load_finitesets(_env: &mut Env) {}

fn load_tlc(_env: &mut Env) {}

fn load_bags(_env: &mut Env) {}
