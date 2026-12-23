use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::ast::{IntDomain, State, Value};
use crate::integer_set::IntegerSet;

pub fn value_to_json(v: &Value) -> serde_json::Value {
    match v {
        Value::Bool(b) => serde_json::Value::Bool(*b),
        Value::Int(n) => serde_json::Value::Number((*n).into()),
        Value::Str(s) => serde_json::Value::String(s.to_string()),
        Value::Model(m) => serde_json::json!({ "__model": m.to_string() }),
        Value::IntSet(d) => serde_json::json!({ "__symbolic_set": d.name() }),
        Value::InfiniteSet(set) => {
            let set = set.describe();
            serde_json::json!({
                "__symbolic_set": set.base,
                "without": value_to_json(&Value::set(set.missing)),
                "with": value_to_json(&Value::set(set.added)),
            })
        }
        Value::LazySet(set) => serde_json::json!({ "__symbolic_set": set.to_string() }),
        Value::LazyFn(function) => {
            serde_json::json!({ "__symbolic_function": function.to_string() })
        }
        Value::Set(set) => serde_json::Value::Array(set.iter().map(value_to_json).collect()),
        Value::Fn(map) => {
            let entries: Vec<serde_json::Value> = map
                .iter()
                .map(|(k, v)| serde_json::json!([value_to_json(k), value_to_json(v)]))
                .collect();
            serde_json::json!({ "__fn": entries })
        }
        Value::Record(fields) => {
            let obj: serde_json::Map<String, serde_json::Value> = fields
                .iter()
                .map(|(k, v)| (k.to_string(), value_to_json(v)))
                .collect();
            serde_json::Value::Object(obj)
        }
        Value::Tuple(elems) => {
            serde_json::json!({ "__tuple": elems.iter().map(value_to_json).collect::<Vec<_>>() })
        }
    }
}

/// The set `Nat`, `Int`, `STRING` or one that differs from them in finitely many
/// elements that `obj` describes, as [`value_to_json`] or the JSON of a
/// counterexample ([`crate::checker::value_to_json`]) writes it.
fn symbolic_set(obj: &serde_json::Map<String, serde_json::Value>) -> Option<Value> {
    let base = obj
        .get("__symbolic_set")
        .or_else(|| obj.get("base"))
        .or_else(|| obj.get("symbolic_set"))?
        .as_str()?;
    if base == IntDomain::String.name() {
        return Some(Value::IntSet(IntDomain::String));
    }
    let listed = |key: &str| {
        obj.get(key)
            .map_or_else(|| Some(Value::set(BTreeSet::new())), json_to_value)
    };
    let set = IntegerSet::described(base, listed("without")?, listed("with")?)?;
    Some(set.into_value())
}

pub fn json_to_value(j: &serde_json::Value) -> Option<Value> {
    match j {
        serde_json::Value::Bool(b) => Some(Value::Bool(*b)),
        serde_json::Value::Number(n) => Some(Value::Int(n.as_i64()?)),
        serde_json::Value::String(s) => Some(Value::Str(Arc::from(s.as_str()))),
        serde_json::Value::Array(arr) => {
            let set: std::collections::BTreeSet<Value> =
                arr.iter().filter_map(json_to_value).collect();
            Some(Value::set(set))
        }
        serde_json::Value::Object(obj) => {
            if let Some(m) = obj.get("__model") {
                return Some(Value::Model(Arc::from(m.as_str()?)));
            }
            let elements_unlisted = obj.get("elements").is_some_and(serde_json::Value::is_null);
            if elements_unlisted || obj.contains_key("__symbolic_set") {
                return symbolic_set(obj);
            }
            if obj.contains_key("__symbolic_function") {
                return None;
            }
            if let Some(fn_arr) = obj.get("__fn") {
                let entries = fn_arr.as_array()?;
                let map: BTreeMap<Value, Value> = entries
                    .iter()
                    .filter_map(|e| {
                        let arr = e.as_array()?;
                        let k = json_to_value(arr.first()?)?;
                        let v = json_to_value(arr.get(1)?)?;
                        Some((k, v))
                    })
                    .collect();
                return Some(Value::func(map));
            }
            if let Some(tuple_arr) = obj.get("__tuple") {
                let elems: Vec<Value> = tuple_arr
                    .as_array()?
                    .iter()
                    .filter_map(json_to_value)
                    .collect();
                return Some(Value::tuple(elems));
            }
            let fields: BTreeMap<Arc<str>, Value> = obj
                .iter()
                .filter_map(|(k, v)| Some((Arc::from(k.as_str()), json_to_value(v)?)))
                .collect();
            Some(Value::record(fields))
        }
        serde_json::Value::Null => None,
    }
}

pub fn state_to_json(state: &State, vars: &[Arc<str>]) -> serde_json::Value {
    let obj: serde_json::Map<String, serde_json::Value> = vars
        .iter()
        .enumerate()
        .filter_map(|(i, var)| {
            let val = state.values.get(i)?;
            Some((var.to_string(), value_to_json(val)))
        })
        .collect();
    serde_json::Value::Object(obj)
}

pub fn json_to_state(j: &serde_json::Value, vars: &[Arc<str>]) -> Option<State> {
    let obj = j.as_object()?;
    let values: Vec<Value> = vars
        .iter()
        .map(|var| {
            obj.get(var.as_ref())
                .and_then(json_to_value)
                .unwrap_or(Value::Bool(false))
        })
        .collect();
    Some(State { values })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_infinite_set_of_integers_is_read_back_as_it_was_written() {
        let integers = |domain| IntegerSet::of(&Value::IntSet(domain)).expect("a set of integers");
        let finite = |values: &[Value]| {
            IntegerSet::of(&Value::set(values.iter().cloned().collect())).expect("a finite set")
        };
        let (nat, int) = (integers(IntDomain::Nat), integers(IntDomain::Int));
        let idle = Value::Model(Arc::from("idle"));
        for set in [
            nat.clone(),
            int.clone(),
            nat.difference(&finite(&[Value::Int(0), Value::Int(1000)])),
            nat.union(&finite(&[idle, Value::Int(-1)])),
            int.difference(&nat),
        ] {
            let value = set.into_value();
            let written = value_to_json(&value);
            assert_eq!(json_to_value(&written), Some(value), "{written}");
        }
        let counterexample = |value: &Value| {
            serde_json::from_str(&crate::checker::value_to_json(value)).expect("valid JSON")
        };
        for value in [
            nat.clone().into_value(),
            Value::IntSet(IntDomain::String),
            nat.difference(&finite(&[Value::Int(0), Value::Int(1000)]))
                .into_value(),
            int.difference(&nat)
                .union(&finite(&[Value::Int(7)]))
                .into_value(),
        ] {
            let written: serde_json::Value = counterexample(&value);
            assert_eq!(json_to_value(&written), Some(value), "{written}");
        }
    }

    #[test]
    fn a_record_with_the_fields_of_an_infinite_set_is_read_back_as_a_record() {
        let record = |fields: &[(&str, &str)]| {
            Value::record(
                fields
                    .iter()
                    .map(|(name, value)| (Arc::from(*name), Value::Str(Arc::from(*value))))
                    .collect(),
            )
        };
        for value in [
            record(&[("base", "Nat"), ("symbolic_set", "x")]),
            record(&[("symbolic_set", "Nat")]),
            record(&[("symbolic_set", "Nat"), ("elements", "null")]),
        ] {
            for written in [
                value_to_json(&value),
                serde_json::from_str(&crate::checker::value_to_json(&value)).expect("valid JSON"),
            ] {
                assert_eq!(json_to_value(&written), Some(value.clone()), "{written}");
            }
        }
    }
}
