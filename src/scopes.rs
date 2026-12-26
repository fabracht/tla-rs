//! Names kept apart so that each means what it means where it is written.
//!
//! The evaluator looks a name up where it is used: a bound name and the definition of a
//! `LET` operator are in scope in every operator called from there too. In TLA+ a name
//! belongs to the text that binds it. The two agree as long as no binder has the name of
//! something that an operator called inside it reads, so such a binder gets another name
//! before the spec is evaluated ([`separate_names`], [`separate_instances`]).
//!
//! The `WITH` expressions of an instance that a `LET` declares are kept apart from the text
//! around it. Before a definition is used anywhere, each binder they can read gets a name that
//! nothing else has, in the text and in them ([`own_instance_scopes`]), so that it still means
//! that binder after other modules' expressions are substituted next to it.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use std::sync::Arc;

use crate::ast::{Expr, FairnessConstraint, InstanceDecl, SafetyProperty, Spec, Value};
use crate::eval::{
    Definitions, STACK_GROWTH, STACK_RED_ZONE, let_definition, mentions, names_let_instance,
    visit_subexpressions,
};
use crate::substitution::{
    SharedDefinitions, declared_instance, is_exchangeable, is_owned, name_without_level,
    names_given_to_instance, owned_name, owning, separated,
};

/// Stands for a text, in 128 bits.
type Fingerprint = (u64, u64);

/// Hashes the words of a text into the two halves of a [`Fingerprint`], each folding the
/// product of the word and what came before it with a constant of its own.
struct TextHasher(u64, u64);

impl Default for TextHasher {
    fn default() -> Self {
        Self(0x243F_6A88_85A3_08D3, 0x1319_8A2E_0370_7344)
    }
}

impl Hasher for TextHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
        self.write_u64(bytes.len() as u64);
    }

    fn write_u8(&mut self, value: u8) {
        self.write_u64(u64::from(value));
    }

    fn write_u32(&mut self, value: u32) {
        self.write_u64(u64::from(value));
    }

    fn write_u64(&mut self, value: u64) {
        let folded = |state: u64, constant: u64| {
            let product = u128::from(state ^ value) * u128::from(constant);
            (product >> 64) as u64 ^ product as u64
        };
        let first = folded(self.0, 0x9E37_79B9_7F4A_7C15);
        let second = folded(self.1.rotate_left(29), 0xC2B2_AE3D_27D4_EB4F);
        (self.0, self.1) = (first.wrapping_add(self.1), second.wrapping_add(self.0));
    }

    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }
}

fn fingerprint_of(text: &impl Hash) -> Fingerprint {
    let mut hasher = TextHasher::default();
    text.hash(&mut hasher);
    (hasher.0, hasher.1)
}

/// How many plain members a value has at most to count by them in [`outline_of_call`].
const OUTLINED_MEMBERS: usize = 8;

/// A number for the call of the operator `body` with `args`, to look it up by, mostly
/// another for other arguments. A set, function, record or tuple among them counts by its
/// members when they are few and plain, and by its address otherwise, since reading a large
/// one costs more than the call: an equal one held elsewhere has another number.
pub(crate) fn outline_of_call(body: &Arc<Expr>, args: &[Expr]) -> u64 {
    let mut hasher = OutlineHasher::default();
    Arc::as_ptr(body).hash(&mut hasher);
    args.iter().for_each(|arg| outline(arg, &mut hasher));
    hasher.finish()
}

fn outline(expr: &Expr, hasher: &mut OutlineHasher) {
    std::mem::discriminant(expr).hash(hasher);
    match expr {
        Expr::Lit(Value::Set(elements)) => {
            outline_members(Arc::as_ptr(elements), elements.iter(), hasher);
        }
        Expr::Lit(Value::Tuple(elements)) => {
            outline_members(Arc::as_ptr(elements), elements.iter(), hasher);
        }
        Expr::Lit(Value::Fn(map)) => Arc::as_ptr(map).hash(hasher),
        Expr::Lit(Value::Record(fields)) => {
            outline_members(Arc::as_ptr(fields), fields.values(), hasher);
        }
        Expr::Lit(value) => value.hash(hasher),
        Expr::Var(name) | Expr::Prime(name) => name.hash(hasher),
        Expr::RecordLit(fields) | Expr::RecordSet(fields) => {
            for (name, value) in fields {
                name.hash(hasher);
                outline(value, hasher);
            }
        }
        Expr::Case(branches) => {
            for (condition, value) in branches {
                outline(condition, hasher);
                outline(value, hasher);
            }
        }
        Expr::Except(function, updates) => {
            outline(function, hasher);
            for (path, value) in updates {
                path.iter().for_each(|key| outline(key, hasher));
                outline(value, hasher);
            }
        }
        Expr::TupleAccess(tuple, index) => {
            index.hash(hasher);
            outline(tuple, hasher);
        }
        _ => {
            let Some(parts) = Parts::of(expr) else {
                return;
            };
            parts.names.iter().for_each(|name| name.hash(hasher));
            stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || {
                for part in parts.first.into_iter().flatten() {
                    outline(part, hasher);
                }
                for part in parts.others {
                    outline(part, hasher);
                }
            });
        }
    }
}

fn outline_members<'a, T>(
    address: *const T,
    members: impl ExactSizeIterator<Item = &'a Value> + Clone,
    hasher: &mut OutlineHasher,
) {
    let is_plain = |member: &Value| {
        matches!(
            member,
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_)
        )
    };
    if members.len() <= OUTLINED_MEMBERS && members.clone().all(is_plain) {
        members.for_each(|member| member.hash(hasher));
    } else {
        address.hash(hasher);
    }
}

/// Folds the words of a text into one number, for a table whose entries are compared in full.
#[derive(Default)]
struct OutlineHasher(u64);

impl Hasher for OutlineHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
    }

    fn write_u8(&mut self, value: u8) {
        self.write_u64(u64::from(value));
    }

    fn write_u64(&mut self, value: u64) {
        let product = u128::from(self.0.rotate_left(29) ^ value ^ 0x243F_6A88_85A3_08D3)
            * u128::from(0x9E37_79B9_7F4A_7C15_u64);
        self.0 = (product >> 64) as u64 ^ product as u64;
    }

    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }
}

/// The fingerprints of what the binders of one text are around, by address. Each is made of
/// those of its parts, so that a text nested in others is read once and not again for each.
#[derive(Default)]
struct Texts(HashMap<*const Expr, Fingerprint>);

impl Texts {
    /// Of what the binders of the `shared` names are around in the operator `params` `body`,
    /// which must outlive the use of the result.
    fn of(shared: &BTreeSet<Arc<str>>, params: &[Arc<str>], body: &Expr) -> Self {
        let texts = RefCell::new(Self::default());
        visit_binders(params, body, &|names, inside| {
            if names.iter().any(|name| shared.contains(name)) {
                texts.borrow_mut().around(inside);
            }
        });
        texts.into_inner()
    }

    /// The fingerprints of `inside`, what a binder is around, found once for each part.
    fn around(&mut self, inside: &[&Expr]) -> Vec<Fingerprint> {
        let mut known = |part: &Expr| {
            let fingerprint = self.add(part);
            self.0.insert(std::ptr::from_ref(part), fingerprint);
            fingerprint
        };
        inside.iter().map(|part| known(part)).collect()
    }

    fn add(&mut self, expr: &Expr) -> Fingerprint {
        if let Some(fingerprint) = self.0.get(&std::ptr::from_ref(expr)) {
            return *fingerprint;
        }
        stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || {
            let Some(parts) = Parts::of(expr) else {
                return fingerprint_of(expr);
            };
            let binds = binds(expr);
            parts.fingerprint(expr, |part| {
                let fingerprint = self.add(part);
                if binds {
                    self.0.insert(std::ptr::from_ref(part), fingerprint);
                }
                fingerprint
            })
        })
    }

    fn fingerprint(&self, expr: &Expr) -> Fingerprint {
        if let Some(fingerprint) = self.0.get(&std::ptr::from_ref(expr)) {
            return *fingerprint;
        }
        match Parts::of(expr) {
            Some(parts) => parts.fingerprint(expr, |part| self.fingerprint(part)),
            None => fingerprint_of(expr),
        }
    }

    fn inside(&self, inside: &[&Expr]) -> Vec<Fingerprint> {
        inside.iter().map(|expr| self.fingerprint(expr)).collect()
    }
}

/// Whether `expr` is a binder, or the `LET` that holds the parameters of an operator.
fn binds(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Let(..)
            | Expr::Forall(..)
            | Expr::Exists(..)
            | Expr::Choose(..)
            | Expr::ChooseUnbounded(..)
            | Expr::FnDef(..)
            | Expr::SetFilter(..)
            | Expr::SetMap(..)
            | Expr::Lambda(..)
    )
}

/// The names that an expression has itself and the expressions it is made of, for the kinds
/// that [`Texts`] makes the fingerprint of from those of the parts.
struct Parts<'a> {
    names: &'a [Arc<str>],
    first: [Option<&'a Expr>; 3],
    others: &'a [Expr],
}

impl<'a> Parts<'a> {
    fn new(names: &'a [Arc<str>], first: [Option<&'a Expr>; 3], others: &'a [Expr]) -> Self {
        Self {
            names,
            first,
            others,
        }
    }

    /// The fingerprint of `expr`, which these are the parts of, `of_part` giving theirs.
    fn fingerprint(
        self,
        expr: &Expr,
        mut of_part: impl FnMut(&'a Expr) -> Fingerprint,
    ) -> Fingerprint {
        let mut hasher = TextHasher::default();
        std::mem::discriminant(expr).hash(&mut hasher);
        self.names.hash(&mut hasher);
        self.others.len().hash(&mut hasher);
        for part in self.first.into_iter().flatten().chain(self.others) {
            of_part(part).hash(&mut hasher);
        }
        (hasher.0, hasher.1)
    }

    fn of(expr: &'a Expr) -> Option<Self> {
        let one = std::slice::from_ref::<Arc<str>>;
        let parts = match expr {
            Expr::Let(name, first, second)
            | Expr::Forall(name, first, second)
            | Expr::Exists(name, first, second)
            | Expr::Choose(name, first, second)
            | Expr::FnDef(name, first, second)
            | Expr::SetFilter(name, first, second)
            | Expr::SetMap(name, first, second)
            | Expr::CustomOp(name, first, second) => {
                Self::new(one(name), [Some(first), Some(second), None], &[])
            }
            Expr::ChooseUnbounded(name, part)
            | Expr::LabeledAction(name, part)
            | Expr::RecordAccess(part, name) => Self::new(one(name), [Some(part), None, None], &[]),
            Expr::Lambda(params, body) => Self::new(params, [Some(body), None, None], &[]),
            Expr::FnCall(name, args) => Self::new(one(name), [None; 3], args),
            Expr::QualifiedCall(instance, name, args) => {
                Self::new(one(name), [Some(instance), None, None], args)
            }
            Expr::And(first, second)
            | Expr::Or(first, second)
            | Expr::Implies(first, second)
            | Expr::Equiv(first, second)
            | Expr::Eq(first, second)
            | Expr::Neq(first, second)
            | Expr::In(first, second)
            | Expr::NotIn(first, second)
            | Expr::Add(first, second)
            | Expr::Sub(first, second)
            | Expr::Mul(first, second)
            | Expr::Div(first, second)
            | Expr::Mod(first, second)
            | Expr::Lt(first, second)
            | Expr::Le(first, second)
            | Expr::Gt(first, second)
            | Expr::Ge(first, second)
            | Expr::SetRange(first, second)
            | Expr::Union(first, second)
            | Expr::Intersect(first, second)
            | Expr::SetMinus(first, second)
            | Expr::Subset(first, second)
            | Expr::FnApp(first, second)
            | Expr::FnMerge(first, second)
            | Expr::SingleFn(first, second)
            | Expr::FunctionSet(first, second)
            | Expr::Append(first, second)
            | Expr::Concat(first, second)
            | Expr::LeadsTo(first, second)
            | Expr::BoxAction(first, second)
            | Expr::DiamondAction(first, second)
            | Expr::Exp(first, second)
            | Expr::BitwiseAnd(first, second)
            | Expr::ActionCompose(first, second)
            | Expr::SelectSeq(first, second)
            | Expr::SortSeq(first, second)
            | Expr::BagIn(first, second)
            | Expr::BagAdd(first, second)
            | Expr::BagSub(first, second)
            | Expr::SqSubseteq(first, second)
            | Expr::BagOfAll(first, second)
            | Expr::CopiesIn(first, second) => {
                Self::new(&[], [Some(first), Some(second), None], &[])
            }
            Expr::Not(part)
            | Expr::Neg(part)
            | Expr::Powerset(part)
            | Expr::Cardinality(part)
            | Expr::BigUnion(part)
            | Expr::Domain(part)
            | Expr::Len(part)
            | Expr::Head(part)
            | Expr::Tail(part)
            | Expr::Always(part)
            | Expr::Eventually(part)
            | Expr::EnabledOp(part)
            | Expr::IsFiniteSet(part)
            | Expr::SeqSet(part)
            | Expr::TransitiveClosure(part)
            | Expr::ReflexiveTransitiveClosure(part)
            | Expr::Permutations(part)
            | Expr::TLCEval(part)
            | Expr::IsABag(part)
            | Expr::BagToSet(part)
            | Expr::SetToBag(part)
            | Expr::BagUnion(part)
            | Expr::SubBag(part)
            | Expr::BagCardinality(part) => Self::new(&[], [Some(part), None, None], &[]),
            Expr::If(condition, first, second) | Expr::SubSeq(condition, first, second) => {
                Self::new(&[], [Some(condition), Some(first), Some(second)], &[])
            }
            Expr::SetEnum(parts) | Expr::TupleLit(parts) | Expr::Cartesian(parts) => {
                Self::new(&[], [None; 3], parts)
            }
            _ => return None,
        };
        Some(parts)
    }
}

/// The new name of each binder, by its name and, for one kept apart from others of that
/// name, the text it is around, so every copy of a definition gets the same names.
type GivenNames = BTreeMap<(Arc<str>, Vec<Fingerprint>), Arc<str>>;

/// The names the binders of a spec get. A binder is any place that gives a name a
/// meaning in a part of the text: a quantifier and the like, an operator's parameter, a
/// `LAMBDA`'s, or a `LET`.
pub(crate) struct Separation {
    /// The names every binder is kept apart from.
    taken: BTreeSet<Arc<str>>,
    /// The names of several binders that a `LET` operator or function reads, or of a `LET`
    /// value that some step primes: a value has no next value, whatever else has its name.
    shared: BTreeSet<Arc<str>>,
    given: RefCell<GivenNames>,
    /// Those of the operator whose binders are being named.
    texts: RefCell<Texts>,
    used: Rc<RefCell<UsedNames>>,
}

/// The names of a spec, and the first number to try for the next name made from each.
struct UsedNames {
    names: HashSet<Arc<str>>,
    next: BTreeMap<Arc<str>, usize>,
}

impl UsedNames {
    fn of(names: HashSet<Arc<str>>) -> Rc<RefCell<Self>> {
        let next = BTreeMap::new();
        Rc::new(RefCell::new(Self { names, next }))
    }

    fn unused(&mut self, name: &str) -> Arc<str> {
        let written = name_without_level(name);
        let level = self.next.entry(written.into()).or_default();
        loop {
            let new = crate::substitution::name_at_level(written, *level);
            *level += 1;
            if self.names.insert(new.clone()) {
                return new;
            }
        }
    }
}

impl Separation {
    fn concerns(&self, name: &Arc<str>) -> bool {
        is_exchangeable(name)
            && !is_owned(name)
            && (self.taken.contains(name) || self.shared.contains(name))
    }

    /// The names of the binders `names`, which are around `inside`.
    pub(crate) fn names(&self, names: &[Arc<str>], inside: &[&Expr]) -> Vec<Arc<str>> {
        names.iter().map(|name| self.name(name, inside)).collect()
    }

    fn name(&self, name: &Arc<str>, inside: &[&Expr]) -> Arc<str> {
        if !self.concerns(name) {
            return name.clone();
        }
        let around = match self.shared.contains(name) {
            true => self.texts.borrow().inside(inside),
            false => Vec::new(),
        };
        let key = (name.clone(), around);
        self.given
            .borrow_mut()
            .entry(key)
            .or_insert_with(|| self.used.borrow_mut().unused(name))
            .clone()
    }

    fn applies_to(&self, params: &[Arc<str>], body: &Expr) -> bool {
        params.iter().any(|param| self.concerns(param))
            || visit_subexpressions(body, &|part| match part {
                Expr::Forall(name, ..)
                | Expr::Exists(name, ..)
                | Expr::Choose(name, ..)
                | Expr::ChooseUnbounded(name, _)
                | Expr::FnDef(name, ..)
                | Expr::SetFilter(name, ..)
                | Expr::SetMap(name, ..) => self.concerns(name),
                Expr::Lambda(params, _) => params.iter().any(|param| self.concerns(param)),
                Expr::Let(name, binding, _) => {
                    self.concerns(name)
                        || let_definition(binding).is_some_and(|(params, _)| {
                            params.iter().any(|param| self.concerns(param))
                        })
                }
                _ => false,
            })
    }

    fn operator(
        self: &Rc<Self>,
        params: &[Arc<str>],
        body: &Expr,
    ) -> Option<(Vec<Arc<str>>, Expr)> {
        if !self.applies_to(params, body) {
            return None;
        }
        if !self.shared.is_empty() {
            self.texts.replace(Texts::of(&self.shared, params, body));
        }
        let separate = separated(params, body, self.clone());
        self.texts.take();
        Some(separate)
    }

    fn separate(self: &Rc<Self>, expr: &mut Expr) {
        if let Some((_, separate)) = self.operator(&[], expr) {
            *expr = separate;
        }
    }

    fn separate_definitions(self: &Rc<Self>, definitions: &mut Definitions) {
        let mut separate = SharedDefinitions::new();
        for definition in definitions.values_mut() {
            let written = definition.1.clone();
            if let Some((_, separate)) = separate.get(&Arc::as_ptr(&written)) {
                *definition = separate.clone();
                continue;
            }
            if let Some((params, body)) = self.operator(&definition.0, &written) {
                *definition = (params, Arc::new(body));
            }
            separate.insert(Arc::as_ptr(&written), (written, definition.clone()));
        }
    }
}

/// The names bound around the instances that the `LET`s of one definition declare. The `WITH`
/// expressions of such an instance are kept apart from the text, where nothing tells whose
/// name they read, so each binder they can read gets a name that no other text of the run has.
pub(crate) struct InstanceScopes {
    module: Arc<str>,
    declared: Vec<InstanceDecl>,
    given: RefCell<GivenNames>,
    next: Cell<usize>,
    read: RefCell<BTreeMap<Arc<str>, ReadNames>>,
}

/// What an instance reads instead of each name; `None` for a name that several binders around
/// its uses have, none of which is around its declaration.
type ReadNames = BTreeMap<Arc<str>, Option<Arc<str>>>;

impl InstanceScopes {
    /// The new names of the binders `names`, which are around `inside`.
    pub(crate) fn names(&self, names: &[Arc<str>], inside: &[&Expr]) -> Vec<Arc<str>> {
        let used: BTreeSet<Arc<str>> = inside.iter().flat_map(|expr| let_instances(expr)).collect();
        let name = |name: &Arc<str>| {
            let is_read = is_exchangeable(name)
                && !is_owned(name)
                && used.iter().any(|alias| self.can_read(alias, name));
            match is_read {
                true => self.owned(name, inside),
                false => name.clone(),
            }
        };
        names.iter().map(name).collect()
    }

    fn owned(&self, name: &Arc<str>, inside: &[&Expr]) -> Arc<str> {
        let around = inside.iter().map(|part| fingerprint_of(*part)).collect();
        self.given
            .borrow_mut()
            .entry((name.clone(), around))
            .or_insert_with(|| {
                let number = self.next.replace(self.next.get() + 1);
                owned_name(name, &self.module, number)
            })
            .clone()
    }

    /// Whether the instance `alias` can read a `name` bound around it: a `WITH` expression
    /// has it, or its module can declare it and no `WITH` expression is for it, or `alias` is
    /// that of a copy that was given the name.
    fn can_read(&self, alias: &str, name: &Arc<str>) -> bool {
        let base = declared_instance(alias);
        let is_of = |instance: &&InstanceDecl| instance.alias.as_deref() == Some(base);
        let is_given = names_given_to_instance(alias).any(|given| given == &**name);
        is_given
            || self.declared.iter().find(is_of).is_some_and(|instance| {
                let withs = &instance.substitutions;
                !instance.params.contains(name)
                    && (withs.iter().all(|(target, _)| target != name)
                        || withs.iter().any(|(_, with)| {
                            mentions(with, name)
                                || let_instances(with)
                                    .iter()
                                    .any(|other| self.can_read(other, name))
                        }))
            })
    }

    /// Notes that a use of the instance `alias` is where `subs` give names.
    pub(crate) fn read_by(&self, alias: &str, subs: &[(Arc<str>, Expr)]) {
        let mut read = self.read.borrow_mut();
        for (from, to) in subs {
            if let Expr::Var(to) = to
                && is_owned(to)
                && self.can_read(alias, from)
            {
                read.entry(alias.into())
                    .or_default()
                    .entry(from.clone())
                    .and_modify(|noted| *noted = noted.take().filter(|noted| noted == to))
                    .or_insert_with(|| Some(to.clone()));
            }
        }
    }

    fn renames(&self, alias: &str) -> Vec<(Arc<str>, Expr)> {
        let read = self.read.borrow();
        let renames = read.get(alias).into_iter().flatten();
        renames
            .filter_map(|(from, to)| Some((from.clone(), Expr::Var(to.clone()?))))
            .collect()
    }
}

/// The instances of `LET`s that `expr` uses.
fn let_instances(expr: &Expr) -> BTreeSet<Arc<str>> {
    let used = RefCell::new(BTreeSet::new());
    visit_nodes(expr, &|part| {
        if let Expr::Var(alias) | Expr::FnCall(alias, _) = part
            && names_let_instance(part)
        {
            used.borrow_mut().insert(alias.clone());
        }
        if let Expr::QualifiedCall(instance, ..) = part
            && let Expr::Var(alias) | Expr::FnCall(alias, _) = instance.as_ref()
            && names_let_instance(instance)
        {
            used.borrow_mut().insert(alias.clone());
        }
    });
    used.into_inner()
}

/// The operator `params` `body` of `module` and `declared`, the instances its `LET`s declare,
/// with a name of its own for each binder that one of these can read, also for a parameter of
/// an instance that one in its `WITH` expressions can read. `next` is the number of the next
/// such name.
pub(crate) fn own_instance_scopes(
    module: &Arc<str>,
    next: usize,
    (params, body): (&[Arc<str>], &Expr),
    declared: &[InstanceDecl],
) -> (Vec<Arc<str>>, Expr, Vec<InstanceDecl>, usize) {
    let scopes = Rc::new(InstanceScopes {
        module: module.clone(),
        declared: declared.to_vec(),
        given: RefCell::default(),
        next: Cell::new(next),
        read: RefCell::default(),
    });
    let used = used_instances(body, declared);
    let bound = match declared.iter().all(|instance| is_used(instance, &used)) {
        true => BTreeSet::new(),
        false => names_bound_in(params, body),
    };
    let (params, body) = owning(params, body, &[], &scopes);
    let mut instances = declared.to_vec();
    for instance in instances.iter_mut().rev() {
        let renames = instance
            .alias
            .iter()
            .flat_map(|alias| scopes.renames(alias));
        let withs: Vec<&Expr> = instance
            .substitutions
            .iter()
            .map(|(_, with)| with)
            .collect();
        let params = scopes.names(&instance.params, &withs);
        let own = instance.params.iter().zip(&params);
        let renames: Vec<(Arc<str>, Expr)> = renames
            .chain(own.map(|(from, to)| (from.clone(), Expr::Var(to.clone()))))
            .filter(|(from, to)| !matches!(to, Expr::Var(to) if to == from))
            .collect();
        instance.params = params;
        let is_written = |name: &Arc<str>| instance.substitutions.iter().any(|(to, _)| to == name);
        let implicit: Vec<(Arc<str>, Expr)> = renames
            .iter()
            .filter(|(from, _)| !is_written(from))
            .cloned()
            .collect();
        for (_, with) in &mut instance.substitutions {
            *with = owning(&[], with, &renames, &scopes).1;
        }
        instance.substitutions.extend(implicit);
        if !is_used(instance, &used) {
            let given: Vec<(Arc<str>, Expr)> = bound
                .iter()
                .filter(|name| instance.substitutions.iter().all(|(to, _)| to != *name))
                .map(|name| (name.clone(), Expr::Var(name.clone())))
                .collect();
            instance.substitutions.extend(given);
        }
    }
    (params, body, instances, scopes.next.get())
}

/// The instances of `declared` that `body` uses, itself or in the `WITH` of another that it
/// uses.
fn used_instances(body: &Expr, declared: &[InstanceDecl]) -> BTreeSet<Arc<str>> {
    let mut used = BTreeSet::new();
    let mut pending: Vec<Arc<str>> = let_instances(body).into_iter().collect();
    while let Some(alias) = pending.pop() {
        let base = declared_instance(&alias);
        let withs = declared
            .iter()
            .filter(|instance| instance.alias.as_deref() == Some(base))
            .flat_map(|instance| &instance.substitutions);
        let more: Vec<Arc<str>> = withs.flat_map(|(_, with)| let_instances(with)).collect();
        if used.insert(Arc::from(base)) {
            pending.extend(more);
        }
    }
    used
}

/// Whether `instance` is one of `used`, or none that a `LET` declares.
fn is_used(instance: &InstanceDecl, used: &BTreeSet<Arc<str>>) -> bool {
    instance
        .alias
        .as_ref()
        .is_none_or(|alias| !crate::ast::is_let_instance_alias(alias) || used.contains(alias))
}

/// The parameters of an operator and the names that its body binds. Where in the body the
/// `LET` of an instance that nothing uses stands is not known, so any of them can be the one
/// that such an instance leaves out.
fn names_bound_in(params: &[Arc<str>], body: &Expr) -> BTreeSet<Arc<str>> {
    let bound = RefCell::new(BTreeSet::new());
    visit_binders(params, body, &|names, _| {
        bound.borrow_mut().extend(names.iter().cloned());
    });
    bound.into_inner()
}

/// Calls `visit` with `expr` and each part of it, as written.
fn visit_nodes(expr: &Expr, visit: &dyn Fn(&Expr)) {
    visit_subexpressions(expr, &|part| {
        visit(part);
        false
    });
}

/// Calls `visit` with each operator of `spec`: its parameters and its body.
fn visit_operators<'a>(spec: &'a Spec, visit: &mut dyn FnMut(&'a [Arc<str>], &'a Expr)) {
    for (params, body) in spec.definitions.values() {
        visit(params, body);
    }
    spec.init
        .iter()
        .chain(&spec.next)
        .chain(&spec.invariants)
        .chain(&spec.assumes)
        .chain(&spec.temporal_assumptions)
        .chain(spec.liveness_properties.iter().map(|p| &p.formula))
        .chain(
            spec.safety_properties
                .iter()
                .map(|property| match property {
                    SafetyProperty::Init { predicate, .. } => predicate,
                    SafetyProperty::Action { formula, .. } => formula,
                }),
        )
        .chain(
            spec.fairness
                .iter()
                .flat_map(|constraint| match constraint {
                    FairnessConstraint::Weak(subscript, action)
                    | FairnessConstraint::Strong(subscript, action) => [subscript, action],
                }),
        )
        .chain(
            spec.instances
                .iter()
                .flat_map(|instance| instance.substitutions.iter().map(|(_, expr)| expr)),
        )
        .for_each(|expr| visit(&[], expr));
    for (name, domain, body) in &spec.quantified_fairness {
        visit(&[], domain);
        visit(std::slice::from_ref(name), body);
    }
}

/// Every name in some operators.
#[derive(Default)]
struct Names {
    added: HashSet<*const Expr>,
    names: HashSet<Arc<str>>,
}

impl Names {
    fn add(&mut self, params: &[Arc<str>], body: &Expr) {
        if !self.added.insert(std::ptr::from_ref(body)) {
            return;
        }
        self.names.extend(params.iter().cloned());
        let names = RefCell::new(&mut self.names);
        let add = |name: &Arc<str>| {
            let mut names = names.borrow_mut();
            if !names.contains(name) {
                names.insert(name.clone());
            }
        };
        visit_nodes(body, &|node| crate::eval::visit_names(node, &add));
    }
}

fn add_name(names: &mut BTreeSet<Arc<str>>, name: &Arc<str>) {
    if !names.contains(name) {
        names.insert(name.clone());
    }
}

/// Adds to `names` those that `expr` uses as a value or as an operator, `params` apart.
fn add_names_read(names: &mut BTreeSet<Arc<str>>, expr: &Expr, params: &[Arc<str>]) {
    let names = RefCell::new(names);
    let add = |name: &Arc<str>| {
        if !params.contains(name) {
            add_name(&mut names.borrow_mut(), name);
        }
    };
    visit_nodes(expr, &|part| match part {
        Expr::Var(name) | Expr::Prime(name) | Expr::FnCall(name, _) => add(name),
        Expr::Unchanged(names) => names.iter().for_each(add),
        _ => {}
    });
}

/// The names that the binders of some operators bind, and those that a step primes.
#[derive(Default)]
struct Bindings {
    /// The bodies already counted: a definition of an instance has two names, and those of
    /// the root are in the definitions of the run too.
    added: HashSet<*const Expr>,
    binders: BTreeSet<Arc<str>>,
    /// The names of `LET` values.
    values: BTreeSet<Arc<str>>,
    /// Whether some `LET` is of an operator or a function.
    has_let_definition: bool,
    /// The names in `x'` and `UNCHANGED x`.
    primed: BTreeSet<Arc<str>>,
}

/// What the `LET` definitions of some operators read.
#[derive(Default)]
struct LetReads {
    added: HashSet<*const Expr>,
    /// The names the `LET` operators and functions read, and those they are defined by.
    by_definitions: BTreeSet<Arc<str>>,
    /// The names each `LET` value reads.
    values: BTreeMap<Arc<str>, BTreeSet<Arc<str>>>,
}

/// Calls `bound` with each binder of the operator `params` `body`: its names, and what they
/// are around.
fn visit_binders(params: &[Arc<str>], body: &Expr, bound: &impl Fn(&[Arc<str>], &[&Expr])) {
    bound(params, &[body]);
    visit_nodes(body, &|node| match node {
        Expr::Forall(name, _, body)
        | Expr::Exists(name, _, body)
        | Expr::Choose(name, _, body)
        | Expr::ChooseUnbounded(name, body)
        | Expr::FnDef(name, _, body)
        | Expr::SetFilter(name, _, body)
        | Expr::SetMap(name, _, body) => bound(std::slice::from_ref(name), &[body]),
        Expr::Lambda(params, body) => bound(params, &[body]),
        Expr::Let(name, binding, body) if name.as_ref() != "_params" => {
            match let_definition(binding) {
                Some((params, operator)) => {
                    bound(&params, &[operator]);
                    bound(std::slice::from_ref(name), &[binding, body]);
                }
                None => bound(std::slice::from_ref(name), &[body]),
            }
        }
        _ => {}
    });
}

impl Bindings {
    fn add(&mut self, params: &[Arc<str>], body: &Expr) {
        if !self.added.insert(std::ptr::from_ref(body)) {
            return;
        }
        params
            .iter()
            .for_each(|param| add_name(&mut self.binders, param));
        let found = RefCell::new(self);
        visit_nodes(body, &|node| {
            let mut found = found.borrow_mut();
            match node {
                Expr::Prime(name) => add_name(&mut found.primed, name),
                Expr::Unchanged(names) => found.primed.extend(names.iter().cloned()),
                Expr::Forall(name, ..)
                | Expr::Exists(name, ..)
                | Expr::Choose(name, ..)
                | Expr::ChooseUnbounded(name, _)
                | Expr::FnDef(name, ..)
                | Expr::SetFilter(name, ..)
                | Expr::SetMap(name, ..) => add_name(&mut found.binders, name),
                Expr::Lambda(params, _) => found.binders.extend(params.iter().cloned()),
                Expr::Let(name, binding, _) if name.as_ref() != "_params" => {
                    add_name(&mut found.binders, name);
                    match let_definition(binding) {
                        Some((params, _)) => {
                            found.has_let_definition = true;
                            found.binders.extend(params);
                        }
                        None => add_name(&mut found.values, name),
                    }
                }
                _ => {}
            }
        });
    }

    /// The names of `LET` values that some step primes, one of another binder then.
    fn primed_values(&self) -> impl Iterator<Item = Arc<str>> {
        self.values.intersection(&self.primed).cloned()
    }
}

impl LetReads {
    fn add(&mut self, body: &Expr) {
        if !self.added.insert(std::ptr::from_ref(body)) {
            return;
        }
        let found = RefCell::new(self);
        visit_nodes(body, &|node| {
            if let Expr::Let(name, binding, _) = node
                && name.as_ref() != "_params"
            {
                let mut found = found.borrow_mut();
                match let_definition(binding) {
                    Some((params, _)) => {
                        add_name(&mut found.by_definitions, name);
                        add_names_read(&mut found.by_definitions, binding, &params);
                    }
                    None => {
                        let read = found.values.entry(name.clone()).or_default();
                        add_names_read(read, binding, &[]);
                    }
                }
            }
        });
    }

    /// The names a `LET` operator or function reads, itself or through `LET` values.
    fn reached_by_definitions(&self) -> BTreeSet<Arc<str>> {
        let mut reached = self.by_definitions.clone();
        let mut pending: Vec<Arc<str>> = reached.iter().cloned().collect();
        while let Some(name) = pending.pop() {
            for read in self.values.get(&name).into_iter().flatten() {
                if reached.insert(read.clone()) {
                    pending.push(read.clone());
                }
            }
        }
        reached
    }
}

/// What the binders of each of `candidates` are around, to tell the names of several.
struct BinderTexts<'a> {
    candidates: &'a BTreeSet<Arc<str>>,
    first: BTreeMap<Arc<str>, Vec<Fingerprint>>,
    shared: BTreeSet<Arc<str>>,
}

impl BinderTexts<'_> {
    fn add(&mut self, params: &[Arc<str>], body: &Expr) {
        if self.shared.len() == self.candidates.len() {
            return;
        }
        let of_body = RefCell::new(Texts::default());
        let texts = RefCell::new(self);
        visit_binders(params, body, &|names, inside| {
            let mut texts = texts.borrow_mut();
            for name in names {
                if texts.candidates.contains(name) && !texts.shared.contains(name) {
                    texts.bound(name, of_body.borrow_mut().around(inside));
                }
            }
        });
    }

    fn bound(&mut self, name: &Arc<str>, inside: Vec<Fingerprint>) {
        match self.first.get(name) {
            Some(first) if *first != inside => {
                self.shared.insert(name.clone());
            }
            Some(_) => {}
            None => {
                self.first.insert(name.clone(), inside);
            }
        }
    }
}

fn global_names<'a>(
    spec: &'a Spec,
    definitions: &'a Definitions,
) -> impl Iterator<Item = &'a Arc<str>> {
    definitions.keys().chain(&spec.vars).chain(&spec.constants)
}

/// Gives another name to each binder of `spec` that has the name of a definition, a
/// variable or a constant, which the text inside it cannot mean but an operator called
/// there can (one of a module the binder's module does not see, or defined after it), and
/// to each that a `LET` operator or function inside it reads when another binder has the
/// name too: the operator can be passed to where that one is.
pub(crate) fn separate_names(spec: &mut Spec) {
    let mut bindings = Bindings::default();
    visit_operators(spec, &mut |params, body| bindings.add(params, body));
    let mut reads = LetReads::default();
    if bindings.has_let_definition {
        visit_operators(spec, &mut |_, body| reads.add(body));
    }
    let candidates = reads.reached_by_definitions();
    let mut binders = BinderTexts {
        candidates: &candidates,
        first: BTreeMap::new(),
        shared: BTreeSet::new(),
    };
    if bindings.has_let_definition {
        visit_operators(spec, &mut |params, body| binders.add(params, body));
    }
    let mut shared = binders.shared;
    shared.extend(bindings.primed_values());
    let taken: BTreeSet<Arc<str>> = global_names(spec, &spec.definitions).cloned().collect();
    let is_renamed = |name: &Arc<str>| taken.contains(name) || shared.contains(name);
    if !bindings.binders.iter().any(is_renamed) {
        return;
    }
    let mut names = Names::default();
    visit_operators(spec, &mut |params, body| names.add(params, body));
    let used = names.names.iter().chain(&taken).cloned().collect();
    let separation = Rc::new(Separation {
        taken,
        shared,
        given: RefCell::default(),
        texts: RefCell::default(),
        used: UsedNames::of(used),
    });
    separation.separate_definitions(&mut spec.definitions);
    spec.init
        .iter_mut()
        .chain(&mut spec.next)
        .chain(&mut spec.invariants)
        .chain(&mut spec.assumes)
        .chain(&mut spec.temporal_assumptions)
        .chain(spec.liveness_properties.iter_mut().map(|p| &mut p.formula))
        .chain(
            spec.safety_properties
                .iter_mut()
                .map(|property| match property {
                    SafetyProperty::Init { predicate, .. } => predicate,
                    SafetyProperty::Action { formula, .. } => formula,
                }),
        )
        .chain(
            spec.fairness
                .iter_mut()
                .flat_map(|constraint| match constraint {
                    FairnessConstraint::Weak(subscript, action)
                    | FairnessConstraint::Strong(subscript, action) => [subscript, action],
                }),
        )
        .chain(
            spec.instances
                .iter_mut()
                .flat_map(|instance| instance.substitutions.iter_mut().map(|(_, expr)| expr)),
        )
        .for_each(|expr| separation.separate(expr));
    for (name, domain, body) in &mut spec.quantified_fairness {
        separation.separate(domain);
        if let Some((params, separate)) = separation.operator(std::slice::from_ref(name), body) {
            *body = separate;
            if let [new] = params.as_slice() {
                *name = new.clone();
            }
        }
    }
}

/// Calls `visit` with each operator of `definitions`, `spec` and its instances.
#[cfg(not(target_arch = "wasm32"))]
fn visit_all(
    spec: &Spec,
    definitions: &Definitions,
    instances: &crate::eval::ResolvedInstances,
    parameterized: &crate::eval::ParameterizedInstances,
    visit: &mut dyn FnMut(&[Arc<str>], &Expr),
) {
    for (params, body) in definitions.values() {
        visit(params, body);
    }
    visit_operators(spec, visit);
    let of_instances = instances
        .values()
        .chain(parameterized.values().map(|instance| &instance.module_defs));
    for (params, body) in of_instances.flat_map(BTreeMap::values) {
        visit(params, body);
    }
}

/// Gives another name to each binder of the instances of a spec that has the name of
/// something in `definitions`, a variable or a constant of `spec`, of a name a `LET`
/// operator or function of `spec` or of an instance reads, or of a `LET` value whose name
/// a step primes: an operator passed to one of
/// the instances is called inside its binders, and one passed to an instance's constant is
/// given what its binders hold.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn separate_instances(
    spec: &Spec,
    definitions: &Definitions,
    instances: &mut crate::eval::ResolvedInstances,
    parameterized: &mut crate::eval::ParameterizedInstances,
) {
    let mut bindings = Bindings::default();
    visit_all(
        spec,
        definitions,
        instances,
        parameterized,
        &mut |params, body| {
            bindings.add(params, body);
        },
    );
    let mut reads = LetReads::default();
    if bindings.has_let_definition {
        visit_all(
            spec,
            definitions,
            instances,
            parameterized,
            &mut |_, body| reads.add(body),
        );
    }
    let mut taken = reads.reached_by_definitions();
    taken.extend(bindings.primed_values());
    taken.extend(global_names(spec, definitions).cloned());
    if !bindings.binders.iter().any(|name| taken.contains(name)) {
        return;
    }
    let mut names = Names::default();
    visit_all(
        spec,
        definitions,
        instances,
        parameterized,
        &mut |params, body| {
            names.add(params, body);
        },
    );
    let used = UsedNames::of(names.names.iter().chain(&taken).cloned().collect());
    let of_instances = instances.values_mut().chain(
        parameterized
            .values_mut()
            .map(|instance| &mut Arc::make_mut(instance).module_defs),
    );
    for instance in of_instances {
        let separation = Rc::new(Separation {
            taken: taken.clone(),
            shared: BTreeSet::new(),
            given: RefCell::default(),
            texts: RefCell::default(),
            used: used.clone(),
        });
        separation.separate_definitions(instance);
    }
}

/// Makes the copies of `LET` instances that the renaming of the binders around their uses
/// asks for, in `spec`, `definitions` and the instances of the run.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn load_renamed_instances(spec: &Spec, definitions: &Definitions) {
    if !crate::substitution::has_let_instance() {
        return;
    }
    let load = crate::substitution::load_renamed_instances;
    visit_operators(spec, &mut |_, body| load(body));
    definitions.values().for_each(|(_, body)| load(body));
    crate::eval::definitions_of_instances()
        .iter()
        .for_each(|body| load(body));
}
