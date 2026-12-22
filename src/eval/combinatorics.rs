use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::Definitions;
use super::core::eval;
use crate::ast::{Env, Expr, Value};

pub(crate) fn permutations(elements: &[Value]) -> Vec<Vec<Value>> {
    if elements.is_empty() {
        return vec![vec![]];
    }
    let mut result = Vec::new();
    for (i, elem) in elements.iter().enumerate() {
        let mut rest: Vec<Value> = elements[..i].to_vec();
        rest.extend(elements[i + 1..].iter().cloned());
        for mut perm in permutations(&rest) {
            perm.insert(0, elem.clone());
            result.push(perm);
        }
    }
    result
}

pub(crate) fn enumerate_subbags(
    elements: &[(Value, i64)],
    idx: usize,
    current: BTreeMap<Value, Value>,
    results: &mut BTreeSet<Value>,
) {
    if idx >= elements.len() {
        results.insert(Value::func(current));
        return;
    }
    let (elem, max_count) = &elements[idx];
    for count in 0..=*max_count {
        let mut next = current.clone();
        if count > 0 {
            next.insert(elem.clone(), Value::Int(count));
        }
        enumerate_subbags(elements, idx + 1, next, results);
    }
}

/// The sizes `min..=max` a predicate such as `Cardinality(s) <= 2` allows.
#[derive(Debug, Clone, Copy)]
pub(crate) struct AllowedSizes {
    min: i64,
    max: i64,
}

/// The sizes `predicate` allows when it compares `Cardinality(var)`, or twice it,
/// with an integer.
pub(crate) fn allowed_sizes(
    predicate: &Expr,
    var: &Arc<str>,
    env: &mut Env,
    defs: &Definitions,
) -> Option<AllowedSizes> {
    let is_size = |expr: &Expr| {
        matches!(expr, Expr::Cardinality(inner)
            if matches!(inner.as_ref(), Expr::Var(name) if name == var))
    };
    let mut integer = |expr: &Expr| match eval(expr, env, defs) {
        Ok(Value::Int(n)) => Some(n),
        _ => None,
    };
    let at_least = |min| AllowedSizes { min, max: i64::MAX };
    let at_most = AllowedSizes::at_most;
    match predicate {
        Expr::Gt(l, r) if is_size(l) => Some(at_least(integer(r)?.saturating_add(1))),
        Expr::Gt(l, r) if is_size(r) => Some(at_most(integer(l)?.saturating_sub(1))),
        Expr::Gt(l, r) => match l.as_ref() {
            Expr::Mul(size, two) if is_size(size) && integer(two)? == 2 => {
                Some(at_least(integer(r)?.div_euclid(2).saturating_add(1)))
            }
            _ => None,
        },
        Expr::Ge(l, r) if is_size(l) => Some(at_least(integer(r)?)),
        Expr::Ge(l, r) if is_size(r) => Some(at_most(integer(l)?)),
        Expr::Lt(l, r) if is_size(l) => Some(at_most(integer(r)?.saturating_sub(1))),
        Expr::Lt(l, r) if is_size(r) => Some(at_least(integer(l)?.saturating_add(1))),
        Expr::Le(l, r) if is_size(l) => Some(at_most(integer(r)?)),
        Expr::Le(l, r) if is_size(r) => Some(at_least(integer(l)?)),
        Expr::Eq(l, r) if is_size(l) => integer(r).map(|size| AllowedSizes {
            min: size,
            max: size,
        }),
        Expr::Eq(l, r) if is_size(r) => integer(l).map(|size| AllowedSizes {
            min: size,
            max: size,
        }),
        _ => None,
    }
}

pub(crate) fn k_combinations<T: Clone>(elements: &[T], k: usize) -> Vec<Vec<T>> {
    let n = elements.len();
    if k > n {
        return vec![];
    }
    if k == 0 {
        return vec![vec![]];
    }
    if k == n {
        return vec![elements.to_vec()];
    }

    let mut result = Vec::new();
    let mut indices: Vec<usize> = (0..k).collect();

    loop {
        result.push(indices.iter().map(|&i| elements[i].clone()).collect());

        let mut i = k as i32 - 1;
        while i >= 0 && indices[i as usize] == n - k + i as usize {
            i -= 1;
        }
        if i < 0 {
            break;
        }

        indices[i as usize] += 1;
        for j in (i as usize + 1)..k {
            indices[j] = indices[j - 1] + 1;
        }
    }
    result
}

impl AllowedSizes {
    pub(crate) fn at_most(max: i64) -> Self {
        AllowedSizes { min: 0, max }
    }

    /// The allowed sizes of the subsets of a set of `length` elements.
    fn within(self, length: usize) -> std::ops::Range<usize> {
        let min = usize::try_from(self.min).unwrap_or(0);
        let max = usize::try_from(self.max).map_or(0, |max| max.saturating_add(1));
        min..max.min(length + 1)
    }
}

/// How many subsets of a set of `length` elements have an allowed size, at most
/// `usize::MAX`.
pub(crate) fn subset_count(length: usize, sizes: AllowedSizes) -> usize {
    let choices = |size: usize| {
        (0..size.min(length - size)).fold(1usize, |count, i| {
            count
                .checked_mul(length - i)
                .map_or(usize::MAX, |count| count / (i + 1))
        })
    };
    sizes
        .within(length)
        .map(choices)
        .fold(0, usize::saturating_add)
}

/// The subsets of `elements` whose size is allowed.
pub(crate) fn subsets_of_sizes(elements: &[Value], sizes: AllowedSizes) -> BTreeSet<Value> {
    sizes
        .within(elements.len())
        .flat_map(|size| k_combinations(elements, size))
        .map(|subset| Value::set(subset.into_iter().collect()))
        .collect()
}

/// The subsets of any set whose size is allowed, when at most the empty one is.
pub(crate) fn at_most_the_empty_subset(sizes: AllowedSizes) -> Option<BTreeSet<Value>> {
    (sizes.max <= 0).then(|| subsets_of_sizes(&[], sizes))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn subsets_are_counted_without_listing_them() {
        let elements: Vec<Value> = (0..10).map(Value::Int).collect();
        for (min, max) in [(0, 2), (3, 7), (9, i64::MAX), (-5, 0), (4, 3), (11, 20)] {
            let sizes = AllowedSizes { min, max };
            assert_eq!(
                subset_count(elements.len(), sizes),
                subsets_of_sizes(&elements, sizes).len(),
                "{min}..={max}"
            );
        }
        assert_eq!(subset_count(101, AllowedSizes::at_most(3)), 171_802);
        assert_eq!(subset_count(101, AllowedSizes::at_most(100)), usize::MAX);
    }

    #[test]
    fn subsets_are_chosen_by_every_comparison_of_their_size() {
        let elements = [Value::Int(1), Value::Int(2), Value::Int(3)];
        let subset: Arc<str> = Arc::from("s");
        let size = || Box::new(Expr::Cardinality(Box::new(Expr::Var(subset.clone()))));
        type Comparison = (fn(Box<Expr>, Box<Expr>) -> Expr, fn(&i64, &i64) -> bool);
        let comparisons: [Comparison; 5] = [
            (Expr::Eq, i64::eq),
            (Expr::Lt, i64::lt),
            (Expr::Le, i64::le),
            (Expr::Gt, i64::gt),
            (Expr::Ge, i64::ge),
        ];
        let count = |predicate: &Expr| {
            let sizes = allowed_sizes(predicate, &subset, &mut Env::new(), &Definitions::default());
            subsets_of_sizes(&elements, sizes.expect("a comparison of the size")).len()
        };
        for bound in [i64::MIN, -2, -1, 0, 1, 2, 3, 4, i64::MAX] {
            let literal = |n| Box::new(Expr::Lit(Value::Int(n)));
            let expected = |holds: &dyn Fn(i64) -> bool| {
                [(0, 1), (1, 3), (2, 3), (3, 1)]
                    .iter()
                    .filter(|(size, _)| holds(*size))
                    .map(|(_, count)| count)
                    .sum::<usize>()
            };
            for (compare, holds) in comparisons {
                assert_eq!(
                    count(&compare(size(), literal(bound))),
                    expected(&|size| holds(&size, &bound)),
                    "the size on the left of {bound}"
                );
                assert_eq!(
                    count(&compare(literal(bound), size())),
                    expected(&|size| holds(&bound, &size)),
                    "the size on the right of {bound}"
                );
            }
            let twice = Box::new(Expr::Mul(size(), literal(2)));
            assert_eq!(
                count(&Expr::Gt(twice, literal(bound))),
                expected(&|size| size * 2 > bound),
                "twice the size > {bound}"
            );
        }
    }
}
