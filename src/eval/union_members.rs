//! Membership in `UNION {[D -> R], ...}` without listing the functions, subsets or records of its
//! members.

use super::Definitions;
use super::compare::{operand, value_contains};
use super::core::{eval, with_each_element};
use super::error::Result;
use super::helpers::is_membership_error;
use super::infinite_sets;
use crate::ast::{Env, Expr, Value};

/// The members of a `UNION`. Everything that they are written with is evaluated, as it is when the
/// `UNION` is built, but one written as `[D -> R]`, `SUBSET S` or `[a : S]` is held by its parts.
pub(super) struct UnionMembers {
    sets: Vec<Value>,
    size: Option<usize>,
}

impl UnionMembers {
    /// Whether a member of the set of sets `sets` is written so that it is held by its parts.
    pub(super) fn are_held_by_parts(sets: &Expr) -> bool {
        match sets {
            Expr::SetEnum(members) => members.len() > 1 && members.iter().any(is_held_by_parts),
            Expr::SetMap(_, _, member) => is_held_by_parts(member),
            _ => false,
        }
    }

    /// The members of `union`, which is `UNION sets`, or its own value for the only one when they are
    /// not listed.
    pub(super) fn evaluate(
        union: &Expr,
        sets: &Expr,
        env: &mut Env,
        defs: &Definitions,
    ) -> Result<Self> {
        let sets = match sets {
            Expr::SetEnum(members) => members
                .iter()
                .map(|member| by_parts(member, env, defs))
                .collect::<Result<Vec<_>>>()?,
            Expr::SetMap(var, domain, member) => match eval(domain, env, defs)? {
                Value::Set(elements) => {
                    with_each_element(var, &elements, env, |env| by_parts(member, env, defs))?
                }
                _ => vec![eval(union, env, defs)?],
            },
            _ => vec![eval(union, env, defs)?],
        };
        infinite_sets::all_sets(&sets)?;
        let size = sets
            .iter()
            .map(infinite_sets::size)
            .try_fold(0usize, |total, size| total.checked_add(size?));
        Ok(Self { sets, size })
    }

    pub(super) fn sets(&self) -> &[Value] {
        &self.sets
    }

    /// The number of elements of all the members, each counted in every member that has it.
    pub(super) fn size(&self) -> Option<usize> {
        self.size
    }

    /// The `UNION` as `eval` builds it.
    pub(super) fn built(&self) -> Result<Value> {
        let sets = self.sets.iter().map(infinite_sets::built);
        operand(infinite_sets::union_of(sets.collect::<Result<Vec<_>>>()?))
    }

    /// Whether the `UNION` has `value`.
    pub(super) fn contain(&self, value: &Value) -> Result<bool> {
        match self.find(value)? {
            Some(is_member) => Ok(is_member),
            None => value_contains(&self.built()?, value),
        }
    }

    /// Whether a member has `value`, or `None` when none has it and it cannot be compared with the
    /// elements of one: the other members decide then whether that is an error, which the `UNION`
    /// has to be built for.
    pub(super) fn find(&self, value: &Value) -> Result<Option<bool>> {
        let mut is_open = false;
        for set in &self.sets {
            match value_contains(set, value) {
                Ok(true) => return Ok(Some(true)),
                Ok(false) => {}
                Err(error) if is_membership_error(&error) => is_open = true,
                Err(error) => return Err(error),
            }
        }
        Ok((!is_open).then_some(false))
    }
}

fn is_held_by_parts(set: &Expr) -> bool {
    matches!(
        set,
        Expr::FunctionSet(..) | Expr::Powerset(_) | Expr::RecordSet(_)
    )
}

/// The value of `set`, held by the values of its parts where [`is_held_by_parts`].
fn by_parts(set: &Expr, env: &mut Env, defs: &Definitions) -> Result<Value> {
    match set {
        Expr::FunctionSet(domain, codomain) => {
            let domain = eval(domain, env, defs)?;
            infinite_sets::functions_by_parts(domain, by_parts(codomain, env, defs)?)
        }
        Expr::Powerset(whole) => infinite_sets::subsets_by_parts(by_parts(whole, env, defs)?),
        Expr::RecordSet(fields) => {
            let fields = fields
                .iter()
                .map(|(name, set)| Ok((name.clone(), by_parts(set, env, defs)?)));
            infinite_sets::records_by_parts(fields.collect::<Result<Vec<_>>>()?)
        }
        _ => eval(set, env, defs),
    }
}
