use super::compare::{entry_at, is_untyped_model, value_contains};
use super::error::{EvalError, Result};
use super::infinite_sets::{apply, updated};
use crate::ast::Value;
use crate::checker::format_value;

/// `[function EXCEPT ![k1]...[kn] = new(@)]`, `keys` being `k1` to `kn`. `None` when a key is
/// outside the domain of the function it is applied to: the function is then unchanged
/// (*Specifying Systems*, page 302) and `new` is not evaluated, as in TLC. A model value differs
/// from every number and string, and no key is in an empty domain.
pub(crate) fn updated_at(
    function: &Value,
    keys: &[Value],
    new: &mut dyn FnMut(Value) -> Result<Value>,
) -> Result<Option<Value>> {
    let Some((key, inner)) = keys.split_first() else {
        return new(function.clone()).map(Some);
    };
    let mut updated_entry = |old: &Value| updated_at(old, inner, new);
    match (function, key) {
        (Value::Record(fields), Value::Str(field)) => {
            let Some(old) = fields.get(field) else {
                return Ok(None);
            };
            Ok(updated_entry(old)?.map(|value| {
                let mut fields = (**fields).clone();
                fields.insert(field.clone(), value);
                Value::record(fields)
            }))
        }
        (Value::Tuple(elements), Value::Int(index)) => {
            let position = usize::try_from(*index)
                .ok()
                .and_then(|at| at.checked_sub(1));
            let Some((position, old)) =
                position.and_then(|position| Some((position, elements.get(position)?)))
            else {
                return Ok(None);
            };
            Ok(updated_entry(old)?.map(|value| {
                let mut elements = (**elements).clone();
                elements[position] = value;
                Value::tuple(elements)
            }))
        }
        (Value::Fn(entries), _) => {
            let Some(old) = entry_at(entries, key)? else {
                return Ok(None);
            };
            Ok(updated_entry(old)?.map(|value| {
                let mut entries = (**entries).clone();
                entries.insert(key.clone(), value);
                Value::func(entries)
            }))
        }
        (Value::LazyFn(function), _) => {
            if !value_contains(&function.domain, key)? {
                return Ok(None);
            }
            let old = apply(function, key.clone())?;
            Ok(updated_entry(&old)?.map(|value| updated(function, key.clone(), value)))
        }
        (Value::Record(_) | Value::Tuple(_), _) if is_untyped_model(key) => Ok(None),
        (Value::Tuple(elements), _) if elements.is_empty() => Ok(None),
        (Value::Record(fields), _) if fields.is_empty() => Ok(None),
        (Value::Record(_) | Value::Tuple(_), _) => Err(EvalError::incomparable(format!(
            "EXCEPT: {} cannot be compared with the elements of the domain of {}",
            format_value(key),
            format_value(function),
        ))),
        _ => Err(EvalError::domain_error(
            "EXCEPT requires a record, function or sequence",
        )),
    }
}
