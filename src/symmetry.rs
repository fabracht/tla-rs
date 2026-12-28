use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{Hash, Hasher};
use std::ops::Range;
use std::rc::Rc;
use std::sync::Arc;

use crate::ast::{State, Value};
use crate::eval::{collection_address, is_known_same};

/// A renaming of the elements of the symmetric sets, each element to an element of
/// its own set.
pub type Permutation = BTreeMap<Value, Value>;

pub struct SymmetryConfig {
    symmetric_sets: Vec<BTreeSet<Value>>,
    elements: Vec<Value>,
    element_index: BTreeMap<Value, usize>,
    set_ranges: Vec<Range<usize>>,
    recent: RefCell<Recent>,
}

/// How many values [`Recent`] keeps of each kind, a power of two.
const REMEMBERED_VALUES: usize = 1 << 12;

/// How many renamings [`Recent`] tells apart.
const REMEMBERED_RENAMINGS: usize = 1 << 10;

/// What was found of the collections that the variables had last, by their address, each with the
/// collection, so that no other one takes its address: a successor has most of the values of the
/// state it comes from.
#[derive(Default)]
struct Recent {
    parts: Vec<Option<(Value, Rc<Occurrences>)>>,
    renamings: BTreeMap<Permutation, usize>,
    images: Vec<Option<RecentImage>>,
}

/// The image of `value` by a renaming, `None` when it is `value` itself.
struct RecentImage {
    value: Value,
    renaming: usize,
    image: Option<Value>,
}

/// The place of the value at `address` among [`REMEMBERED_VALUES`], other for each `renaming`.
fn recent_place(address: usize, renaming: usize) -> usize {
    (address >> 4 ^ address >> 16 ^ renaming.wrapping_mul(0x9e5)) & (REMEMBERED_VALUES - 1)
}

impl SymmetryConfig {
    pub fn new() -> Self {
        Self {
            symmetric_sets: Vec::new(),
            elements: Vec::new(),
            element_index: BTreeMap::new(),
            set_ranges: Vec::new(),
            recent: RefCell::default(),
        }
    }

    pub fn add_symmetric_set(&mut self, elements: BTreeSet<Value>) {
        if elements.len() > 1 {
            let start = self.elements.len();
            for element in &elements {
                self.element_index
                    .insert(element.clone(), self.elements.len());
                self.elements.push(element.clone());
            }
            self.set_ranges.push(start..self.elements.len());
            self.recent = RefCell::default();
            self.symmetric_sets.push(elements);
        }
    }

    /// This symmetry without the sets no state of `states` holds an element of:
    /// every permutation of such a set leaves every state, and every renaming of
    /// one, as it is, so the group without it renames `states` into the same
    /// states, and it may be far smaller. A set with an element held is kept whole.
    pub fn restricted_to<'a>(&self, states: impl IntoIterator<Item = &'a State>) -> Self {
        let members: BTreeSet<Value> = self.symmetric_sets.iter().flatten().cloned().collect();
        let mut held = BTreeSet::new();
        for state in states {
            for value in &state.values {
                collect_members(value, &members, &mut held);
            }
        }
        let mut restricted = Self::new();
        for set in self
            .symmetric_sets
            .iter()
            .filter(|set| !set.is_disjoint(&held))
        {
            restricted.add_symmetric_set(set.clone());
        }
        restricted
    }

    pub fn is_empty(&self) -> bool {
        self.symmetric_sets.is_empty()
    }

    /// How many renamings permute each symmetric set within itself, `None` when
    /// the count overflows `usize`.
    pub fn order(&self) -> Option<usize> {
        self.symmetric_sets.iter().try_fold(1usize, |order, set| {
            (1..=set.len()).try_fold(order, |acc, n| acc.checked_mul(n))
        })
    }

    /// Every renaming that permutes each symmetric set within itself: the group
    /// whose orbits symmetry reduction represents by one state each. `None` when
    /// it has more than `limit` elements.
    pub fn group(&self, limit: usize) -> Option<Vec<Permutation>> {
        let order = self.order()?;
        if order > limit {
            return None;
        }
        let mut group = vec![Permutation::new()];
        for set in &self.symmetric_sets {
            let elements: Vec<Value> = set.iter().cloned().collect();
            let arrangements = arrangements(&elements);
            let elements = &elements;
            group = group
                .iter()
                .flat_map(|partial| {
                    arrangements.iter().map(move |images| {
                        let mut renaming = partial.clone();
                        renaming.extend(elements.iter().cloned().zip(images.iter().cloned()));
                        renaming
                    })
                })
                .collect();
        }
        Some(group)
    }

    /// `state` with every element of the symmetric sets renamed by `permutation`.
    pub fn permute(&self, state: &State, permutation: &Permutation) -> State {
        rename_state(state, permutation).into_owned()
    }

    /// The representative of `state`'s orbit under every renaming that permutes
    /// each symmetric set within itself: two states get the same one exactly when
    /// some renaming maps one to the other, as TLC's SYMMETRY.
    ///
    /// The elements are colored by a renaming-invariant refinement: an element's
    /// color is refined by the contexts it occurs in (each a hash of the path from
    /// its variable, with every enclosing value hashed through the colors of the
    /// elements it holds, sets and functions as unordered collections) until no
    /// color splits. When every element the state holds has a color of its own,
    /// placing the colors in order on each set's elements gives one renaming, and
    /// its image is the representative. Otherwise the first shared color is split
    /// by giving each of its elements in turn a color of its own and refining
    /// again, depth first, and the least image over the renamings reached is the
    /// representative. Elements whose swap leaves the state unchanged lead to the
    /// same images, so only one of them is tried, and elements the state does not
    /// hold are never split.
    pub fn canonicalize<'a>(&self, state: &'a State) -> Cow<'a, State> {
        self.canonical_form(state).0
    }

    /// The representative `canonicalize` gives `state`, with a renaming that maps
    /// `state` to it; elements the renaming leaves in place are not in it.
    pub fn canonical_form<'a>(&self, state: &'a State) -> (Cow<'a, State>, Permutation) {
        if self.symmetric_sets.is_empty() {
            return (Cow::Borrowed(state), Permutation::new());
        }
        let tree = self.occurrences(state);
        let colors = (0..self.elements.len())
            .map(|element| {
                let set = self
                    .set_ranges
                    .iter()
                    .take_while(|range| range.end <= element)
                    .count();
                2 * set + usize::from(!tree.held[element])
            })
            .collect();
        self.least_image(state, &tree, colors)
    }

    fn least_image<'a>(
        &self,
        state: &'a State,
        tree: &Occurrences,
        colors: Vec<usize>,
    ) -> (Cow<'a, State>, Permutation) {
        let colors = tree.refine(colors);
        let Some((first, rest)) = tree.first_shared_color(&colors) else {
            let placement = self.placement(&colors);
            return (self.image(state, &placement), placement);
        };
        let mut representatives: Vec<usize> = Vec::new();
        for element in rest {
            if !std::iter::once(&first)
                .chain(&representatives)
                .any(|&other| self.interchangeable(state, element, other))
            {
                representatives.push(element);
            }
        }
        let individualized = |element: usize| {
            let chosen = colors[element];
            let split = colors
                .iter()
                .enumerate()
                .map(|(other, &color)| match color.cmp(&chosen) {
                    std::cmp::Ordering::Less => color,
                    std::cmp::Ordering::Equal if other == element => color,
                    std::cmp::Ordering::Equal | std::cmp::Ordering::Greater => color + 1,
                })
                .collect();
            self.least_image(state, tree, split)
        };
        representatives
            .into_iter()
            .fold(individualized(first), |least, element| {
                let image = individualized(element);
                if image.0.values < least.0.values {
                    image
                } else {
                    least
                }
            })
    }

    /// The renaming that places each set's elements, in the order of their colors,
    /// on the set's elements in sorted order.
    fn placement(&self, colors: &[usize]) -> Permutation {
        let mut mapping = Permutation::new();
        for range in &self.set_ranges {
            let mut by_color: Vec<usize> = range.clone().collect();
            by_color.sort_by_key(|&element| colors[element]);
            for (element, place) in by_color.into_iter().zip(range.clone()) {
                if element != place {
                    mapping.insert(self.elements[element].clone(), self.elements[place].clone());
                }
            }
        }
        mapping
    }

    fn interchangeable(&self, state: &State, left: usize, right: usize) -> bool {
        let swap: Permutation = [
            (self.elements[left].clone(), self.elements[right].clone()),
            (self.elements[right].clone(), self.elements[left].clone()),
        ]
        .into_iter()
        .collect();
        *self.image(state, &swap) == *state
    }

    /// `state` renamed by `mapping`, with the images of its values looked up among the recent ones.
    fn image<'a>(&self, state: &'a State, mapping: &Permutation) -> Cow<'a, State> {
        let mut recent = self.recent.borrow_mut();
        let known = recent.renamings.get(mapping).copied();
        let renaming = known.unwrap_or_else(|| {
            if recent.renamings.len() == REMEMBERED_RENAMINGS {
                recent.renamings.clear();
                recent.images.clear();
            }
            let renaming = recent.renamings.len();
            recent.renamings.insert(mapping.clone(), renaming);
            renaming
        });
        if recent.images.is_empty() {
            recent.images.resize_with(REMEMBERED_VALUES, || None);
        }
        let images = &mut recent.images;
        let mut image_of = |value: &Value| {
            let Some(address) = collection_address(value) else {
                return renamed(value, mapping);
            };
            let place = recent_place(address, renaming);
            match &images[place] {
                Some(known) if known.renaming == renaming && is_known_same(&known.value, value) => {
                    known.image.clone()
                }
                _ => {
                    let image = renamed(value, mapping);
                    images[place] = Some(RecentImage {
                        value: value.clone(),
                        renaming,
                        image: image.clone(),
                    });
                    image
                }
            }
        };
        let images: Vec<Option<Value>> = state.values.iter().map(&mut image_of).collect();
        if images.iter().all(Option::is_none) {
            return Cow::Borrowed(state);
        }
        let values = images.into_iter().zip(&state.values);
        Cow::Owned(State {
            values: values
                .map(|(image, value)| image.unwrap_or_else(|| value.clone()))
                .collect(),
        })
    }

    /// The values of `state` as a tree in preorder, with the subtrees that hold no
    /// element of the symmetric sets collapsed to their hash.
    fn occurrences(&self, state: &State) -> Occurrences {
        let mut tree = Occurrences::none(self.elements.len());
        for (variable, value) in state.values.iter().enumerate() {
            tree.add(&self.occurrences_in(value), variable as u64);
        }
        tree
    }

    /// The tree of `value` alone, looked up among the recent ones.
    fn occurrences_in(&self, value: &Value) -> Rc<Occurrences> {
        let find = || {
            let mut tree = Occurrences::none(self.elements.len());
            self.flatten(value, None, 0, &mut tree);
            Rc::new(tree)
        };
        let Some(address) = collection_address(value) else {
            return find();
        };
        let parts = &mut self.recent.borrow_mut().parts;
        if parts.is_empty() {
            parts.resize_with(REMEMBERED_VALUES, || None);
        }
        let place = &mut parts[recent_place(address, 0)];
        match place {
            Some((known, tree)) if is_known_same(known, value) => tree.clone(),
            _ => {
                let tree = find();
                *place = Some((value.clone(), tree.clone()));
                tree
            }
        }
    }

    fn flatten(
        &self,
        value: &Value,
        parent: Option<usize>,
        position: u64,
        tree: &mut Occurrences,
    ) -> bool {
        let index = tree.nodes.len();
        if let Some(&element) = self.element_index.get(value) {
            tree.held[element] = true;
            tree.nodes.push(Node {
                parent,
                position,
                content: Content::Member(element),
            });
            return true;
        }
        let tag = match value {
            Value::Set(_) | Value::InfiniteSet(_) => SET_TAG,
            Value::Fn(_) => FN_TAG,
            Value::Record(_) => RECORD_TAG,
            Value::Tuple(_) => TUPLE_TAG,
            Value::Bool(_)
            | Value::Int(_)
            | Value::Str(_)
            | Value::Model(_)
            | Value::IntSet(_)
            | Value::LazySet(_)
            | Value::LazyFn(_) => {
                tree.nodes.push(Node {
                    parent,
                    position,
                    content: Content::Leaf(leaf_hash(value)),
                });
                return false;
            }
        };
        tree.nodes.push(Node {
            parent,
            position,
            content: Content::Composite(tag),
        });
        let me = Some(index);
        let holds = match value {
            Value::Set(s) => s
                .iter()
                .fold(false, |holds, e| self.flatten(e, me, 0, tree) | holds),
            Value::InfiniteSet(set) => {
                let integers = Value::InfiniteSet(Arc::new(set.with_others(BTreeSet::new())));
                tree.nodes.push(Node {
                    parent: me,
                    position: 1,
                    content: Content::Leaf(leaf_hash(&integers)),
                });
                set.others()
                    .iter()
                    .fold(false, |holds, e| self.flatten(e, me, 0, tree) | holds)
            }
            Value::Fn(f) => f.iter().fold(false, |holds, (k, v)| {
                self.flatten_pair(k, v, me, tree) | holds
            }),
            Value::Record(r) => r.iter().fold(false, |holds, (k, v)| {
                self.flatten_pair(&Value::Str(k.clone()), v, me, tree) | holds
            }),
            Value::Tuple(t) => t.iter().enumerate().fold(false, |holds, (i, e)| {
                self.flatten(e, me, i as u64, tree) | holds
            }),
            Value::Bool(_)
            | Value::Int(_)
            | Value::Str(_)
            | Value::Model(_)
            | Value::IntSet(_)
            | Value::LazySet(_)
            | Value::LazyFn(_) => false,
        };
        if !holds {
            tree.nodes.truncate(index + 1);
            tree.nodes[index].content = Content::Leaf(leaf_hash(value));
        }
        holds
    }

    fn flatten_pair(
        &self,
        key: &Value,
        value: &Value,
        parent: Option<usize>,
        tree: &mut Occurrences,
    ) -> bool {
        let index = tree.nodes.len();
        tree.nodes.push(Node {
            parent,
            position: 0,
            content: Content::Composite(PAIR_TAG),
        });
        let me = Some(index);
        let key_holds = self.flatten(key, me, 0, tree);
        let value_holds = self.flatten(value, me, 1, tree);
        key_holds || value_holds
    }
}

const SET_TAG: u64 = 1;
const FN_TAG: u64 = 2;
const RECORD_TAG: u64 = 3;
const TUPLE_TAG: u64 = 4;
const PAIR_TAG: u64 = 5;
const MEMBER_TAG: u64 = 6;
const ROOT_TAG: u64 = 7;

/// The values of a state in preorder: every node after its parent.
struct Occurrences {
    nodes: Vec<Node>,
    held: Vec<bool>,
}

#[derive(Clone, Copy)]
struct Node {
    parent: Option<usize>,
    position: u64,
    content: Content,
}

#[derive(Clone, Copy)]
enum Content {
    Member(usize),
    Leaf(u64),
    Composite(u64),
}

impl Occurrences {
    fn none(elements: usize) -> Self {
        Self {
            nodes: Vec::new(),
            held: vec![false; elements],
        }
    }

    /// Adds the tree of the value of `variable`.
    fn add(&mut self, tree: &Occurrences, variable: u64) {
        let start = self.nodes.len();
        self.nodes.extend(tree.nodes.iter().map(|node| Node {
            parent: node.parent.map(|parent| parent + start),
            position: node.parent.map_or(variable, |_| node.position),
            content: node.content,
        }));
        for (held, is_held) in self.held.iter_mut().zip(&tree.held) {
            *held |= is_held;
        }
    }

    /// `colors` split by the contexts each element occurs in until no color splits
    /// or every held element has a color of its own. The colors are ranks: a split
    /// keeps the order of the colors it splits, so renaming the state renames the
    /// colors with it.
    fn refine(&self, mut colors: Vec<usize>) -> Vec<usize> {
        let mut count = distinct(&colors);
        let mut hashes = vec![0u64; self.nodes.len()];
        let mut sums = vec![0u64; self.nodes.len()];
        let mut contexts = vec![0u64; self.nodes.len()];
        while self.first_shared_color(&colors).is_some() {
            sums.iter_mut().for_each(|sum| *sum = 0);
            for (index, node) in self.nodes.iter().enumerate().rev() {
                hashes[index] = match node.content {
                    Content::Member(element) => mix(MEMBER_TAG, colors[element] as u64),
                    Content::Leaf(hash) => hash,
                    Content::Composite(tag) => mix(tag, sums[index]),
                };
                if let Some(parent) = node.parent {
                    sums[parent] = sums[parent].wrapping_add(mix(hashes[index], node.position));
                }
            }
            let mut signatures = vec![0u64; colors.len()];
            for (index, node) in self.nodes.iter().enumerate() {
                contexts[index] = match node.parent {
                    Some(parent) => mix(mix(contexts[parent], hashes[parent]), node.position),
                    None => mix(ROOT_TAG, node.position),
                };
                if let Content::Member(element) = node.content {
                    signatures[element] = signatures[element].wrapping_add(fmix(contexts[index]));
                }
            }
            let mut order: Vec<usize> = (0..colors.len()).collect();
            order.sort_by_key(|&element| (colors[element], signatures[element]));
            let mut refined = vec![0; colors.len()];
            let mut previous = None;
            let mut refined_count = 0;
            for element in order {
                let key = (colors[element], signatures[element]);
                if previous != Some(key) {
                    refined_count += 1;
                    previous = Some(key);
                }
                refined[element] = refined_count - 1;
            }
            colors = refined;
            if refined_count == count {
                break;
            }
            count = refined_count;
        }
        colors
    }

    /// The least color two held elements share: its first element and the others.
    fn first_shared_color(&self, colors: &[usize]) -> Option<(usize, Vec<usize>)> {
        let mut held: Vec<usize> = (0..colors.len()).filter(|&e| self.held[e]).collect();
        held.sort_by_key(|&element| colors[element]);
        let shared = held
            .windows(2)
            .find(|pair| colors[pair[0]] == colors[pair[1]])?;
        let color = colors[shared[0]];
        let first = shared[0];
        let rest = held
            .into_iter()
            .filter(|&element| element != first && colors[element] == color)
            .collect();
        Some((first, rest))
    }
}

fn distinct(colors: &[usize]) -> usize {
    colors.iter().collect::<BTreeSet<_>>().len()
}

fn fmix(mut x: u64) -> u64 {
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
    x ^= x >> 33;
    x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    x ^ (x >> 33)
}

fn mix(left: u64, right: u64) -> u64 {
    fmix(left.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ fmix(right ^ 0x2545_f491_4f6c_dd1d))
}

/// FNV-1a: a hash that is the same in every run, so representatives are too.
pub(crate) struct Fnv(u64);

impl Fnv {
    pub(crate) fn new() -> Self {
        Self(0xcbf2_9ce4_8422_2325)
    }
}

impl Hasher for Fnv {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.0 = (self.0 ^ u64::from(*byte)).wrapping_mul(0x0100_0000_01b3);
        }
    }
}

fn leaf_hash(value: &Value) -> u64 {
    let mut hasher = Fnv::new();
    value.hash(&mut hasher);
    hasher.finish()
}

fn rename_state<'a>(state: &'a State, mapping: &Permutation) -> Cow<'a, State> {
    match renamed_items(state.values.iter(), |v| renamed(v, mapping), Value::clone) {
        Some(values) => Cow::Owned(State { values }),
        None => Cow::Borrowed(state),
    }
}

/// `value` with every key of `mapping` replaced by its image, borrowed when it
/// holds none.
fn rename<'a>(value: &'a Value, mapping: &Permutation) -> Cow<'a, Value> {
    match renamed(value, mapping) {
        Some(image) => Cow::Owned(image),
        None => Cow::Borrowed(value),
    }
}

/// `value` renamed by `mapping`, when that changes it.
fn renamed(value: &Value, mapping: &Permutation) -> Option<Value> {
    if let Some(image) = mapping.get(value) {
        return Some(image.clone());
    }
    match value {
        Value::Bool(_)
        | Value::Int(_)
        | Value::Str(_)
        | Value::Model(_)
        | Value::IntSet(_)
        | Value::LazySet(_)
        | Value::LazyFn(_) => None,
        Value::Set(s) => {
            renamed_items(s.iter(), |e| renamed(e, mapping), Value::clone).map(Value::set)
        }
        Value::InfiniteSet(set) => {
            renamed_items(set.others().iter(), |e| renamed(e, mapping), Value::clone)
                .map(|others| Value::InfiniteSet(Arc::new(set.with_others(others))))
        }
        Value::Fn(f) => renamed_items(
            f.iter(),
            |(k, v)| renamed_pair(rename(k, mapping), rename(v, mapping)),
            |(k, v)| (k.clone(), v.clone()),
        )
        .map(Value::func),
        Value::Record(r) => renamed_items(
            r.iter(),
            |(k, v)| {
                let key = Value::Str(k.clone());
                let key = match mapping.get(&key) {
                    Some(image) => Cow::Owned(image.clone()),
                    None => Cow::Borrowed(&key),
                };
                renamed_pair(key, rename(v, mapping))
            },
            |(k, v)| (Value::Str(k.clone()), v.clone()),
        )
        .map(Value::func),
        Value::Tuple(t) => {
            renamed_items(t.iter(), |e| renamed(e, mapping), Value::clone).map(Value::tuple)
        }
    }
}

fn renamed_pair(key: Cow<'_, Value>, value: Cow<'_, Value>) -> Option<(Value, Value)> {
    match (key, value) {
        (Cow::Borrowed(_), Cow::Borrowed(_)) => None,
        (key, value) => Some((key.into_owned(), value.into_owned())),
    }
}

/// The items renamed by `rename_item`, which gives an item's image when renaming
/// changes it, with `keep` taking the others as they are; `None` when no item
/// changes, without building anything.
fn renamed_items<I, T, C>(
    items: I,
    rename_item: impl Fn(I::Item) -> Option<T>,
    keep: impl Fn(I::Item) -> T,
) -> Option<C>
where
    I: Iterator + Clone,
    I::Item: Copy,
    C: FromIterator<T>,
{
    let (position, first) = items
        .clone()
        .enumerate()
        .find_map(|(position, item)| rename_item(item).map(|image| (position, image)))?;
    Some(
        items
            .clone()
            .take(position)
            .map(&keep)
            .chain(std::iter::once(first))
            .chain(
                items
                    .skip(position + 1)
                    .map(|item| rename_item(item).unwrap_or_else(|| keep(item))),
            )
            .collect(),
    )
}

/// The elements of `members` that `value` holds, at any depth, added to `held`.
fn collect_members(value: &Value, members: &BTreeSet<Value>, held: &mut BTreeSet<Value>) {
    if members.contains(value) {
        held.insert(value.clone());
        return;
    }
    match value {
        Value::Set(s) => s.iter().for_each(|e| collect_members(e, members, held)),
        Value::InfiniteSet(set) => set
            .others()
            .iter()
            .for_each(|e| collect_members(e, members, held)),
        Value::Fn(f) => f.iter().for_each(|(k, v)| {
            collect_members(k, members, held);
            collect_members(v, members, held);
        }),
        Value::Record(r) => r
            .iter()
            .for_each(|(_, v)| collect_members(v, members, held)),
        Value::Tuple(t) => t.iter().for_each(|e| collect_members(e, members, held)),
        Value::Bool(_)
        | Value::Int(_)
        | Value::Str(_)
        | Value::Model(_)
        | Value::IntSet(_)
        | Value::LazySet(_)
        | Value::LazyFn(_) => {}
    }
}

/// Every ordering of `elements`.
fn arrangements(elements: &[Value]) -> Vec<Vec<Value>> {
    if elements.is_empty() {
        return vec![Vec::new()];
    }
    (0..elements.len())
        .flat_map(|first| {
            let mut rest = elements.to_vec();
            let head = rest.remove(first);
            arrangements(&rest).into_iter().map(move |mut tail| {
                tail.insert(0, head.clone());
                tail
            })
        })
        .collect()
}

impl Default for SymmetryConfig {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;

    fn str_val(s: &str) -> Value {
        Value::Str(Arc::from(s))
    }

    fn mv(s: &str) -> Value {
        Value::Model(Arc::from(s))
    }

    #[test]
    fn empty_symmetry_returns_same_state() {
        let config = SymmetryConfig::new();
        let state = State {
            values: vec![Value::Int(42)],
        };

        let canonical = config.canonicalize(&state);
        assert_eq!(*canonical, state);
    }

    #[test]
    fn single_element_set_no_change() {
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(BTreeSet::from([str_val("a")]));

        let state = State {
            values: vec![str_val("a")],
        };

        let canonical = config.canonicalize(&state);
        assert_eq!(*canonical, state);
    }

    #[test]
    fn canonicalize_merges_functions_keyed_by_symmetric_elements() {
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(BTreeSet::from([mv("p1"), mv("p2"), mv("p3")]));
        let votes = |one: &str| State {
            values: vec![Value::func(
                ["p1", "p2", "p3"]
                    .into_iter()
                    .map(|p| (mv(p), Value::Int(i64::from(p == one))))
                    .collect(),
            )],
        };
        assert_eq!(
            *config.canonicalize(&votes("p1")),
            *config.canonicalize(&votes("p2"))
        );
        assert_eq!(
            *config.canonicalize(&votes("p2")),
            *config.canonicalize(&votes("p3"))
        );
    }

    #[test]
    fn canonicalize_merges_records_holding_symmetric_values() {
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(BTreeSet::from([mv("p1"), mv("p2")]));

        let rec = |first: &str, second: &str| {
            let mut m = BTreeMap::new();
            m.insert(Arc::from("a"), mv(first));
            m.insert(Arc::from("b"), mv(second));
            State {
                values: vec![Value::record(m)],
            }
        };

        assert_eq!(
            *config.canonicalize(&rec("p1", "p2")),
            *config.canonicalize(&rec("p2", "p1")),
            "these two records are images of each other under the permutation, so they \
             must share a canonical form; ordering the traversal by value rather than by \
             field name loses this"
        );
        assert_eq!(
            *config.canonicalize(&rec("p1", "p1")),
            *config.canonicalize(&rec("p2", "p2"))
        );
    }

    #[test]
    fn canonicalize_produces_identical_states_for_symmetric_inputs() {
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(BTreeSet::from([str_val("a"), str_val("b")]));

        let state1 = State {
            values: vec![str_val("a")],
        };
        let state2 = State {
            values: vec![str_val("b")],
        };

        let c1 = config.canonicalize(&state1);
        let c2 = config.canonicalize(&state2);

        assert_eq!(c1, c2);
    }

    #[test]
    fn canonicalize_handles_nested_structures() {
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(BTreeSet::from([str_val("x"), str_val("y")]));

        let inner_set = BTreeSet::from([str_val("y")]);
        let state = State {
            values: vec![Value::set(inner_set)],
        };

        let canonical = config.canonicalize(&state);

        if let Some(Value::Set(s)) = canonical.values.first() {
            assert!(s.contains(&str_val("x")));
            assert!(!s.contains(&str_val("y")));
        } else {
            panic!("expected Set value");
        }
    }

    #[test]
    fn group_holds_every_renaming_of_each_set() {
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set([mv("a"), mv("b"), mv("c")].into_iter().collect());
        config.add_symmetric_set([mv("x"), mv("y")].into_iter().collect());
        let group = config.group(100).expect("12 renamings");
        assert_eq!(group.len(), 12);
        let distinct: BTreeSet<_> = group.iter().collect();
        assert_eq!(distinct.len(), 12, "no renaming repeats");
        assert!(
            group.iter().all(|p| p.len() == 5),
            "each renames all five elements"
        );
        assert!(
            group
                .iter()
                .all(|p| p[&mv("x")] != mv("a") && p[&mv("a")] != mv("x")),
            "elements stay within their own set"
        );
        assert!(config.group(11).is_none(), "more than the limit");
    }

    #[test]
    fn permute_renames_elements_wherever_they_occur() {
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set([mv("a"), mv("b")].into_iter().collect());
        let swap: Permutation = [(mv("a"), mv("b")), (mv("b"), mv("a"))]
            .into_iter()
            .collect();
        let state = State {
            values: vec![mv("a"), Value::tuple(vec![mv("b"), str_val("a")])],
        };
        let renamed = config.permute(&state, &swap);
        assert_eq!(renamed.values[0], mv("b"));
        assert_eq!(renamed.values[1], Value::tuple(vec![mv("a"), str_val("a")]));
    }

    fn functions(domain: &[Value], range: &[Value]) -> Vec<Value> {
        domain
            .iter()
            .fold(vec![BTreeMap::new()], |partials, key| {
                partials
                    .iter()
                    .flat_map(|partial| {
                        range.iter().map(move |value| {
                            let mut extended = partial.clone();
                            extended.insert(key.clone(), value.clone());
                            extended
                        })
                    })
                    .collect()
            })
            .into_iter()
            .map(Value::func)
            .collect()
    }

    fn orbit_representative(config: &SymmetryConfig, state: &State) -> Vec<Value> {
        config
            .group(usize::MAX)
            .expect("small group")
            .iter()
            .map(|permutation| config.permute(state, permutation).values)
            .min()
            .expect("the group holds the identity")
    }

    fn assert_one_canonical_form_per_orbit(config: &SymmetryConfig, states: &[State]) {
        let group = config.group(usize::MAX).expect("small group");
        for state in states {
            let canonical = config.canonicalize(state);
            assert!(
                group
                    .iter()
                    .any(|permutation| config.permute(state, permutation) == *canonical),
                "the canonical form of {state:?} is not one of its renamings"
            );
            for permutation in &group {
                assert_eq!(
                    *config.canonicalize(&config.permute(state, permutation)),
                    *canonical,
                    "{state:?} and its renaming by {permutation:?} are one state"
                );
            }
        }
        let orbits: BTreeSet<Vec<Value>> = states
            .iter()
            .map(|state| orbit_representative(config, state))
            .collect();
        let canonical: BTreeSet<Vec<Value>> = states
            .iter()
            .map(|state| config.canonicalize(state).into_owned().values)
            .collect();
        assert_eq!(canonical.len(), orbits.len());
    }

    #[test]
    fn function_on_the_set_and_an_element_get_one_form_per_orbit() {
        let set = [mv("a"), mv("b"), mv("c")];
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(set.iter().cloned().collect());
        let states: Vec<State> = functions(&set, &[Value::Int(0), Value::Int(1)])
            .into_iter()
            .flat_map(|f| {
                set.iter().map(move |owner| State {
                    values: vec![f.clone(), owner.clone()],
                })
            })
            .collect();
        assert_one_canonical_form_per_orbit(&config, &states);
        let canonical: BTreeSet<Vec<Value>> = states
            .iter()
            .map(|state| config.canonicalize(state).into_owned().values)
            .collect();
        assert_eq!(
            canonical.len(),
            6,
            "four counts of ones, and the owner on a one or a zero where both exist"
        );
    }

    #[test]
    fn function_from_the_set_to_itself_gets_one_form_per_orbit() {
        let set = [mv("a"), mv("b"), mv("c"), mv("d")];
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(set.iter().cloned().collect());
        let states: Vec<State> = functions(&set, &set)
            .into_iter()
            .map(|f| State { values: vec![f] })
            .collect();
        assert_one_canonical_form_per_orbit(&config, &states);
    }

    #[test]
    fn cycles_through_a_large_set_get_one_form_without_trying_every_renaming() {
        let set: Vec<Value> = (0..12).map(|i| mv(&format!("e{i:02}"))).collect();
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(set.iter().cloned().collect());
        let cycles = |order: &[usize], lengths: &[usize]| {
            let mut successor = BTreeMap::new();
            let mut start = 0;
            for length in lengths {
                let cycle = &order[start..start + length];
                for (position, element) in cycle.iter().enumerate() {
                    let next = cycle[(position + 1) % length];
                    successor.insert(set[*element].clone(), set[next].clone());
                }
                start += length;
            }
            State {
                values: vec![Value::func(successor)],
            }
        };
        let in_order: Vec<usize> = (0..12).collect();
        let shuffled = [7, 2, 11, 0, 5, 9, 3, 10, 1, 6, 8, 4];
        let one_cycle = config.canonicalize(&cycles(&in_order, &[12])).into_owned();
        assert_eq!(
            *config.canonicalize(&cycles(&shuffled, &[12])),
            one_cycle,
            "every 12-cycle on the set is a renaming of every other"
        );
        assert_eq!(
            *config.canonicalize(&cycles(&shuffled, &[6, 6])),
            *config.canonicalize(&cycles(&in_order, &[6, 6]))
        );
        assert_ne!(
            *config.canonicalize(&cycles(&in_order, &[6, 6])),
            one_cycle,
            "two 6-cycles are not a renaming of one 12-cycle"
        );
    }

    #[test]
    fn a_symmetric_element_added_to_an_infinite_set_is_renamed() {
        let set = [mv("a"), mv("b"), mv("c")];
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(set.iter().cloned().collect());
        let nat = Value::IntSet(crate::ast::IntDomain::Nat);
        let nat = crate::integer_set::IntegerSet::of(&nat).expect("a set of integers");
        let states: Vec<State> = set
            .iter()
            .flat_map(|added| {
                let with_added = nat
                    .with_others(BTreeSet::from([added.clone()]))
                    .into_value();
                set.iter().map(move |other| State {
                    values: vec![with_added.clone(), other.clone()],
                })
            })
            .collect();
        assert_one_canonical_form_per_orbit(&config, &states);
    }

    #[test]
    fn functions_between_two_symmetric_sets_get_one_form_per_orbit() {
        let nodes = [mv("n1"), mv("n2"), mv("n3")];
        let data = [mv("d1"), mv("d2")];
        let mut config = SymmetryConfig::new();
        config.add_symmetric_set(nodes.iter().cloned().collect());
        config.add_symmetric_set(data.iter().cloned().collect());
        let states: Vec<State> = functions(&nodes, &data)
            .into_iter()
            .flat_map(|f| {
                data.iter().map(move |memory| State {
                    values: vec![f.clone(), memory.clone()],
                })
            })
            .collect();
        assert_one_canonical_form_per_orbit(&config, &states);
    }
}
