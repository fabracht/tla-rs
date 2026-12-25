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
use std::rc::Rc;
use std::sync::Arc;

use crate::ast::{Expr, FairnessConstraint, InstanceDecl, SafetyProperty, Spec};
use crate::eval::{
    Definitions, Fingerprint, fingerprint_of, let_definition, mentions, names_in,
    names_let_instance, visit_subexpressions,
};
use crate::substitution::{
    SharedDefinitions, instance_without_renames, is_exchangeable, is_owned, name_without_level,
    names_given_to_instance, owned_name, owning, separated,
};

/// The fingerprints of the `LET`s, quantifiers, conjunctions and disjunctions of one text, by
/// address, so that one of a text nested in others is not computed again for each of those:
/// each is made of those of its parts.
#[derive(Default)]
struct Texts(HashMap<*const Expr, Fingerprint>);

impl Texts {
    /// Of the text `expr`, which must outlive the use of the result.
    fn of(expr: &Expr) -> Self {
        let texts = RefCell::new(Self::default());
        visit_nodes(expr, &|part| {
            if parts_of(part).is_some() {
                texts.borrow_mut().add(part);
            }
        });
        texts.into_inner()
    }

    fn add(&mut self, expr: &Expr) -> Fingerprint {
        if let Some(fingerprint) = self.0.get(&std::ptr::from_ref(expr)) {
            return *fingerprint;
        }
        let fingerprint = match parts_of(expr) {
            Some((name, parts)) => {
                combined(expr, name, parts.into_iter().map(|part| self.add(part)))
            }
            None => return fingerprint_of(&[expr]),
        };
        self.0.insert(std::ptr::from_ref(expr), fingerprint);
        fingerprint
    }

    fn fingerprint(&self, expr: &Expr) -> Fingerprint {
        if let Some(fingerprint) = self.0.get(&std::ptr::from_ref(expr)) {
            return *fingerprint;
        }
        match parts_of(expr) {
            Some((name, parts)) => {
                let parts = parts.into_iter().map(|part| self.fingerprint(part));
                combined(expr, name, parts)
            }
            None => fingerprint_of(&[expr]),
        }
    }

    fn inside(&self, inside: &[&Expr]) -> Vec<Fingerprint> {
        inside.iter().map(|expr| self.fingerprint(expr)).collect()
    }
}

/// The name that `expr` binds and its parts, for the kinds of expression that [`Texts`]
/// makes the fingerprint of from those of the parts.
fn parts_of(expr: &Expr) -> Option<(Option<&Arc<str>>, Vec<&Expr>)> {
    match expr {
        Expr::Let(name, first, second)
        | Expr::Forall(name, first, second)
        | Expr::Exists(name, first, second) => Some((Some(name), vec![first, second])),
        Expr::And(first, second) | Expr::Or(first, second) => Some((None, vec![first, second])),
        _ => None,
    }
}

fn combined(
    expr: &Expr,
    name: Option<&Arc<str>>,
    parts: impl Iterator<Item = Fingerprint>,
) -> Fingerprint {
    let parts: Vec<Fingerprint> = parts.collect();
    fingerprint_of(&(std::mem::discriminant(expr), name, parts))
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
            self.texts.replace(Texts::of(body));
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
        let around = inside.iter().map(fingerprint_of).collect();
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
        let base = instance_without_renames(alias);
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
    }
    (params, body, instances, scopes.next.get())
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
                let mut names = names_in(binding);
                match let_definition(binding) {
                    Some((params, _)) => {
                        names.retain(|name| !params.contains(name));
                        names.insert(name.clone());
                        found.by_definitions.append(&mut names);
                    }
                    None => found
                        .values
                        .entry(name.clone())
                        .or_default()
                        .append(&mut names),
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

/// The different texts that the binders of each of `candidates` are around, no more than
/// the two that tell it is the name of several.
struct BinderTexts<'a> {
    candidates: &'a BTreeSet<Arc<str>>,
    texts: BTreeMap<Arc<str>, BTreeSet<Vec<Fingerprint>>>,
}

impl BinderTexts<'_> {
    fn add(&mut self, params: &[Arc<str>], body: &Expr) {
        let of_body = Texts::of(body);
        let texts = RefCell::new(self);
        visit_binders(params, body, &|names, inside| {
            texts.borrow_mut().bound(names, inside, &of_body);
        });
    }

    fn bound(&mut self, names: &[Arc<str>], inside: &[&Expr], of_body: &Texts) {
        for name in names.iter().filter(|name| self.candidates.contains(*name)) {
            let texts = self.texts.entry(name.clone()).or_default();
            if texts.len() < 2 {
                texts.insert(of_body.inside(inside));
            }
        }
    }

    fn shared(self) -> BTreeSet<Arc<str>> {
        self.texts
            .into_iter()
            .filter(|(_, texts)| texts.len() > 1)
            .map(|(name, _)| name)
            .collect()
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
        texts: BTreeMap::new(),
    };
    if bindings.has_let_definition {
        visit_operators(spec, &mut |params, body| binders.add(params, body));
    }
    let mut shared = binders.shared();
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
