use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::ast::{DefinitionMap, Expr, InstanceDecl, Spec, UnparsedDefinition, instance_key};
use crate::eval::{Definitions, ParameterizedInstance, ParameterizedInstances};
use crate::parser;
use crate::substitution::{apply_substitutions, substitute_expr};

#[derive(Debug)]
pub enum ModuleError {
    NotFound(Arc<str>),
    ParseError(String),
    CyclicDependency(Arc<str>),
    IoError(String),
}

impl ModuleError {
    pub fn describe(&self, module: &str) -> String {
        match self {
            ModuleError::ParseError(message) => {
                format!("parse error in module {module}: {message}")
            }
            ModuleError::NotFound(_) => {
                format!("module {module} not found (no file {module}.tla in spec directory)")
            }
            ModuleError::CyclicDependency(dep) => format!("cyclic dependency loading module {dep}"),
            ModuleError::IoError(message) => {
                format!("I/O error loading module {module}: {message}")
            }
        }
    }
}

pub struct ModuleRegistry {
    modules: BTreeMap<Arc<str>, Spec>,
    search_paths: Vec<PathBuf>,
    loading_stack: Vec<Arc<str>>,
    overrides: parser::OperatorOverrides,
}

impl ModuleRegistry {
    pub fn new() -> Self {
        Self::with_overrides(parser::OperatorOverrides::new())
    }

    /// A registry that parses each module with the cfg's operator substitutions.
    pub fn with_overrides(overrides: parser::OperatorOverrides) -> Self {
        Self {
            modules: BTreeMap::new(),
            search_paths: Vec::new(),
            loading_stack: Vec::new(),
            overrides,
        }
    }

    pub fn add_search_path(&mut self, path: PathBuf) {
        self.search_paths.push(path);
    }

    pub fn load(&mut self, name: &str, base_path: &Path) -> Result<&Spec, ModuleError> {
        let name: Arc<str> = name.into();

        if self.loading_stack.contains(&name) {
            return Err(ModuleError::CyclicDependency(name));
        }

        if self.modules.contains_key(&name) {
            return self.modules.get(&name).ok_or(ModuleError::NotFound(name));
        }

        let file_path = self.find_module(&name, base_path)?;
        let content = std::fs::read_to_string(&file_path)
            .map_err(|e| ModuleError::IoError(format!("{}: {}", file_path.display(), e)))?;

        self.loading_stack.push(name.clone());

        let file: Arc<str> = file_path.display().to_string().into();
        let parsed = parser::parse_with_overrides(&content, &self.overrides).map_err(|e| {
            let location = match e.span {
                Some(span) => {
                    let (line, column) = crate::source::Source::new(name.clone(), content.as_str())
                        .line_char_col(span.start);
                    format!("{file}:{line}:{column}")
                }
                None => file.to_string(),
            };
            ModuleError::ParseError(format!("{location}: {e}"))
        });

        self.loading_stack.pop();
        let (mut spec, _) = parsed?;
        locate_unparsed(&mut spec, &file);
        self.modules.insert(name.clone(), spec);
        self.modules.get(&name).ok_or(ModuleError::NotFound(name))
    }

    fn find_module(&self, name: &str, base_path: &Path) -> Result<PathBuf, ModuleError> {
        let filename = format!("{}.tla", name);
        let base_dir = base_path.parent().unwrap_or(Path::new("."));
        let candidate = base_dir.join(&filename);
        if candidate.exists() {
            return Ok(candidate);
        }

        for search_path in &self.search_paths {
            let candidate = search_path.join(&filename);
            if candidate.exists() {
                return Ok(candidate);
            }
        }

        Err(ModuleError::NotFound(name.into()))
    }

    pub fn get(&self, name: &str) -> Option<&Spec> {
        self.modules.get(name)
    }

    /// Parses the loaded module `name` again with its uses of the built-in infix
    /// `symbols` applying the definitions it extends.
    fn reparse_with_infix_symbols(
        &mut self,
        name: &Arc<str>,
        base_path: &Path,
        symbols: BTreeSet<Arc<str>>,
    ) -> Result<&Spec, String> {
        let source_path = self
            .find_module(name, base_path)
            .map_err(|error| error.describe(name))?;
        let module = self
            .modules
            .get(name)
            .ok_or_else(|| ModuleError::NotFound(name.clone()).describe(name))?;
        let reparsed =
            reparse_with_infix_symbols(module, &self.overrides, base_path, &source_path, symbols)?;
        self.modules.insert(name.clone(), reparsed);
        self.modules
            .get(name)
            .ok_or_else(|| ModuleError::NotFound(name.clone()).describe(name))
    }

    /// Completes the loaded module `name` with what it extends and instances, as
    /// [`merge_extended_declarations`] does for the root, so an instance of it
    /// sees every definition of the module and not only those written in it.
    pub fn merge_declarations(&mut self, name: &str, base_path: &Path) -> Result<(), String> {
        if !self.modules.contains_key(name) {
            return Ok(());
        }
        let source_path = self
            .find_module(name, base_path)
            .map_err(|error| error.describe(name))?;
        let overrides = self.overrides.clone();
        let Some(module) = self.modules.get_mut(name) else {
            return Ok(());
        };
        module.operator_overrides = overrides;
        merge_module_declarations(module, base_path, &source_path)
    }
}

impl Default for ModuleRegistry {
    fn default() -> Self {
        Self::new()
    }
}

/// Adds the `VARIABLES`, `CONSTANTS` and definitions of the user modules `spec`
/// extends, transitively, as in the module TLC builds from the `EXTENDS` chain:
/// variables and constants ahead of its own, definitions under its own (a module's
/// definition overrides one it extends, the root's override all). A state is
/// indexed by `spec.vars`, and the cfg names definitions, so both must be complete
/// before the cfg is applied and the spec is checked. A module that does not parse is an error, so it is reported
/// before the cfg names a definition it was to provide; a module that cannot be
/// found or read is skipped here, and [`crate::checker::prepare_spec`] reports why.
///
/// An unnamed `INSTANCE M`, in the root or in a module it extends, brings in M's
/// definitions with its `WITH` substitutions applied. Each instantiation keeps its
/// own scope: its definitions are stored under keys of the form `M!Op#n`, and the
/// names inside them are rewritten to those keys, so a definition of the
/// instancing module never replaces one M relies on. M's definitions are then
/// added under their own names, except those of a `LOCAL INSTANCE` in an extended
/// module, which only the definitions of that module see. A named `I == INSTANCE M`
/// in an extended module is added to `spec.instances`, unless the spec declares
/// its own `I`, so `I!Op` resolves in the definitions it brings in; so is each
/// named instance `J` that an unnamed instance's module declares, as `M!J#n` for
/// that instantiation, which its definitions are rewritten to call. The standard modules
/// instanced modules depend on, and those that cannot be found or read, are added
/// to `spec.instances`, for [`crate::checker::prepare_spec`] to load or warn about.
pub fn merge_extended_declarations(spec: &mut Spec, spec_path: &Path) -> Result<(), String> {
    merge_module_declarations(spec, spec_path, spec_path)
}

fn locate_unparsed(spec: &mut Spec, file: &Arc<str>) {
    for (_, body) in spec.definitions.values_mut() {
        if let Expr::Unparsed(unparsed) = body.as_ref() {
            let located = UnparsedDefinition {
                file: Some(file.clone()),
                ..unparsed.as_ref().clone()
            };
            *body = Arc::new(Expr::Unparsed(Arc::new(located)));
        }
    }
}

/// `spec` parsed again from `source_path` with its uses of the built-in infix
/// `symbols` applying the definitions it extends.
fn reparse_with_infix_symbols(
    spec: &Spec,
    overrides: &parser::OperatorOverrides,
    spec_path: &Path,
    source_path: &Path,
    symbols: BTreeSet<Arc<str>>,
) -> Result<Spec, String> {
    let file: Arc<str> = source_path.display().to_string().into();
    let content = std::fs::read_to_string(source_path).map_err(|e| format!("{file}: {e}"))?;
    let symbols = spec.infix_symbols.iter().cloned().chain(symbols).collect();
    let (mut reparsed, _) = parser::parse_with_infix_symbols(&content, overrides, &symbols)
        .map_err(|e| format!("{file}: {e}"))?;
    reparsed.operator_overrides = spec.operator_overrides.clone();
    if source_path != spec_path {
        locate_unparsed(&mut reparsed, &file);
    }
    Ok(reparsed)
}

fn merge_module_declarations(
    spec: &mut Spec,
    spec_path: &Path,
    source_path: &Path,
) -> Result<(), String> {
    let mut resolver = InstanceResolver::new(spec_path, spec.operator_overrides.clone());
    let mut visited = Vec::new();
    let mut declarations = Declarations::default();
    for module in &spec.extends {
        collect_declarations(module, &mut resolver, &mut visited, &mut declarations)?;
    }
    let imports = resolver.imports(&spec.instances, &mut Vec::new())?;
    declarations.import(&imports, imports.links.iter());
    declarations
        .instances
        .extend(imports.instances.iter().cloned());

    let inherited: BTreeSet<Arc<str>> = extended_infix_symbols(
        &imported_modules(&spec.extends, &spec.instances),
        &mut resolver,
        &mut Vec::new(),
    )
    .difference(&spec.infix_symbols)
    .cloned()
    .collect();
    if !inherited.is_empty() {
        *spec = reparse_with_infix_symbols(
            spec,
            &spec.operator_overrides,
            spec_path,
            source_path,
            inherited,
        )?;
        return merge_module_declarations(spec, spec_path, source_path);
    }

    let imported = imported_definitions(&imports, imports.links.iter(), &spec.definitions);
    for inst in spec
        .instances
        .iter_mut()
        .filter(|inst| inst.alias.is_some())
    {
        inst.substitutions = rename_substitutions(&inst.substitutions, &imported);
    }
    declarations.add(
        &spec.vars,
        &spec.constants,
        &spec.definitions,
        &spec.operator_arities,
    );
    spec.vars = declarations.vars;
    spec.constants = declarations.constants;
    spec.definitions = declarations.definitions;
    spec.operator_arities = declarations.operator_arities;
    spec.theorem_names.extend(declarations.theorem_names);
    for inst in declarations.instances {
        if !spec.instances.iter().any(|own| own.alias == inst.alias) {
            spec.instances.push(inst);
        }
    }
    for module in resolver.deferred_modules {
        let loaded = spec.extends.contains(&module)
            || spec.instances.iter().any(|inst| inst.module_name == module);
        if !loaded {
            spec.instances.push(InstanceDecl {
                alias: None,
                params: Vec::new(),
                module_name: module,
                substitutions: Vec::new(),
                local: false,
            });
        }
    }
    Ok(())
}

/// The module whose definition of `name` the module `spec` sees through the
/// modules it extends and instances without a name, transitively, as
/// [`merge_extended_declarations`] merges them: a module's own definition wins
/// over the ones it brings in, and a later module over an earlier one. `None` when
/// none of them defines `name`.
pub fn definition_home(spec: &Spec, name: &str, spec_path: &Path) -> Option<Arc<str>> {
    home_of(spec, name, spec_path, false)
}

/// The module holding the definition of `name` that `spec` sees through its
/// modules, leaving out definitions declared `LOCAL`, which the modules
/// importing theirs do not see.
pub fn visible_definition_home(spec: &Spec, name: &str, spec_path: &Path) -> Option<Arc<str>> {
    home_of(spec, name, spec_path, true)
}

/// Whether every definition of `name` among `spec`'s modules is declared
/// `LOCAL`, so that `spec` does not see any of them.
pub fn definition_is_local(spec: &Spec, name: &str, spec_path: &Path) -> bool {
    definition_home(spec, name, spec_path).is_some()
        && visible_definition_home(spec, name, spec_path).is_none()
}

fn home_of(spec: &Spec, name: &str, spec_path: &Path, visible_only: bool) -> Option<Arc<str>> {
    let mut registry = ModuleRegistry::new();
    home_among(
        &imported_modules(&spec.extends, &spec.instances),
        name,
        spec_path,
        &mut registry,
        &mut Vec::new(),
        visible_only,
    )
}

fn declares_local(registry: &ModuleRegistry, module: &str, name: &str, spec_path: &Path) -> bool {
    let Ok(path) = registry.find_module(module, spec_path) else {
        return false;
    };
    let Ok(content) = std::fs::read_to_string(path) else {
        return false;
    };
    let Ok(tokens) = crate::lexer::Lexer::new(&content).tokenize() else {
        return false;
    };
    tokens.windows(3).any(|unit| {
        matches!(
            unit,
            [
                crate::lexer::Token::Local,
                crate::lexer::Token::Ident(local),
                crate::lexer::Token::EqEq | crate::lexer::Token::LParen | crate::lexer::Token::LBracket,
            ] if local.as_ref() == name
        )
    })
}

/// Whether a module `spec` extends, directly or through other extended modules,
/// defines `name`: one that shares `spec`'s constants, unlike an instanced one.
pub fn defined_through_extends(spec: &Spec, name: &str, spec_path: &Path) -> bool {
    let mut registry = ModuleRegistry::new();
    let mut pending: Vec<Arc<str>> = spec.extends.clone();
    let mut seen: Vec<Arc<str>> = Vec::new();
    while let Some(module) = pending.pop() {
        if seen.contains(&module) || crate::stdlib::is_stdlib_module(&module) {
            continue;
        }
        seen.push(module.clone());
        let Ok(loaded) = registry.load(&module, spec_path) else {
            continue;
        };
        if loaded.definitions.contains_key(name) {
            return true;
        }
        pending.extend(loaded.extends.iter().cloned());
    }
    false
}

pub fn module_parse_errors(spec: &Spec, spec_path: &Path) -> Vec<String> {
    let root = spec_path.file_stem().map(|stem| stem.to_string_lossy());
    let mut registry = ModuleRegistry::new();
    let mut pending = referenced_modules(spec);
    let mut seen: BTreeSet<Arc<str>> = BTreeSet::new();
    let mut errors = Vec::new();
    while let Some(module) = pending.pop() {
        if crate::stdlib::is_stdlib_module(&module)
            || root.as_deref() == Some(module.as_ref())
            || !seen.insert(module.clone())
        {
            continue;
        }
        match registry.load(&module, spec_path) {
            Ok(loaded) => {
                errors.extend(loaded.unparsed_definitions().map(ToString::to_string));
                pending.extend(referenced_modules(loaded));
            }
            Err(error @ ModuleError::ParseError(_)) => errors.push(error.describe(&module)),
            Err(_) => continue,
        }
    }
    errors
}

fn referenced_modules(spec: &Spec) -> Vec<Arc<str>> {
    spec.extends
        .iter()
        .chain(spec.instances.iter().map(|inst| &inst.module_name))
        .rev()
        .cloned()
        .collect()
}

fn imported_modules(extends: &[Arc<str>], instances: &[InstanceDecl]) -> Vec<Arc<str>> {
    let unnamed = instances
        .iter()
        .filter(|inst| inst.alias.is_none())
        .map(|inst| &inst.module_name);
    extends
        .iter()
        .chain(unnamed)
        .filter(|module| !crate::stdlib::is_stdlib_module(module))
        .cloned()
        .collect()
}

fn home_among(
    modules: &[Arc<str>],
    name: &str,
    spec_path: &Path,
    registry: &mut ModuleRegistry,
    visiting: &mut Vec<Arc<str>>,
    visible_only: bool,
) -> Option<Arc<str>> {
    let mut home = None;
    for module in modules {
        if visiting.contains(module) {
            continue;
        }
        let Ok(loaded) = registry.load(module, spec_path) else {
            continue;
        };
        if loaded.definitions.contains_key(name) {
            if !(visible_only && declares_local(registry, module, name, spec_path)) {
                home = Some(module.clone());
            }
            continue;
        }
        let imported = imported_modules(&loaded.extends, &loaded.instances);
        visiting.push(module.clone());
        if let Some(found) =
            home_among(&imported, name, spec_path, registry, visiting, visible_only)
        {
            home = Some(found);
        }
        visiting.pop();
    }
    home
}

#[derive(Default)]
struct Declarations {
    vars: Vec<Arc<str>>,
    constants: Vec<Arc<str>>,
    definitions: DefinitionMap,
    operator_arities: BTreeMap<Arc<str>, Option<usize>>,
    instances: Vec<InstanceDecl>,
    theorem_names: std::collections::BTreeSet<Arc<str>>,
}

impl Declarations {
    fn add(
        &mut self,
        vars: &[Arc<str>],
        constants: &[Arc<str>],
        definitions: &DefinitionMap,
        operator_arities: &BTreeMap<Arc<str>, Option<usize>>,
    ) {
        for (name, definition) in definitions {
            self.theorem_names.remove(name);
            self.definitions.insert(name.clone(), definition.clone());
            match operator_arities.get(name) {
                Some(arguments) => self.operator_arities.insert(name.clone(), *arguments),
                None => self.operator_arities.remove(name),
            };
        }
        for var in vars {
            self.theorem_names.remove(var);
            if !self.vars.contains(var) {
                self.vars.push(var.clone());
            }
        }
        for constant in constants {
            self.theorem_names.remove(constant);
            if !self.constants.contains(constant) {
                self.constants.push(constant.clone());
            }
        }
    }

    fn import<'a>(&mut self, imports: &Imports, visible: impl Iterator<Item = &'a Link>) {
        self.definitions.extend(imports.scoped.clone());
        for link in visible {
            if let Some(definition) = imports.scoped.get(&link.key) {
                self.operator_arities.remove(&link.name);
                self.definitions
                    .insert(link.name.clone(), definition.clone());
                if link.theorem {
                    self.theorem_names.insert(link.name.clone());
                } else {
                    self.theorem_names.remove(&link.name);
                }
            }
        }
    }
}

/// The built-in infix symbols that `modules` define, and those defined by what
/// they extend or instance without a name, except through a `LOCAL INSTANCE`.
fn extended_infix_symbols(
    modules: &[Arc<str>],
    resolver: &mut InstanceResolver,
    seen: &mut Vec<Arc<str>>,
) -> BTreeSet<Arc<str>> {
    let mut symbols = BTreeSet::new();
    for name in modules {
        if crate::stdlib::is_stdlib_module(name) || seen.contains(name) {
            continue;
        }
        seen.push(name.clone());
        let Ok(module) = resolver.registry.load(name, &resolver.spec_path) else {
            continue;
        };
        let public_instances: Vec<InstanceDecl> = module
            .instances
            .iter()
            .filter(|inst| !inst.local)
            .cloned()
            .collect();
        let inner = imported_modules(&module.extends, &public_instances);
        symbols.extend(
            parser::REDEFINABLE_INFIX_SYMBOLS
                .iter()
                .map(|&symbol| Arc::<str>::from(symbol))
                .filter(|symbol| {
                    module.defined_infix_symbols.contains(symbol)
                        && !module.local_infix_symbols.contains(symbol)
                }),
        );
        symbols.extend(extended_infix_symbols(&inner, resolver, seen));
    }
    symbols
}

fn collect_declarations(
    name: &Arc<str>,
    resolver: &mut InstanceResolver,
    visited: &mut Vec<Arc<str>>,
    declarations: &mut Declarations,
) -> Result<(), String> {
    if crate::stdlib::is_stdlib_module(name) || visited.contains(name) {
        return Ok(());
    }
    visited.push(name.clone());
    let module = match resolver.registry.load(name, &resolver.spec_path) {
        Ok(module) => module,
        Err(error @ ModuleError::ParseError(_)) => return Err(error.describe(name)),
        Err(_) => return Ok(()),
    };
    let (extends, instances, vars, constants, definitions, theorem_names, infix_symbols) = (
        module.extends.clone(),
        module.instances.clone(),
        module.vars.clone(),
        module.constants.clone(),
        module.definitions.clone(),
        module.theorem_names.clone(),
        module.infix_symbols.clone(),
    );
    let operator_arities = module.operator_arities.clone();
    for inner in &extends {
        collect_declarations(inner, resolver, visited, declarations)?;
    }
    let inherited: BTreeSet<Arc<str>> = extended_infix_symbols(
        &imported_modules(&extends, &instances),
        resolver,
        &mut Vec::new(),
    )
    .difference(&infix_symbols)
    .cloned()
    .collect();
    let definitions = match inherited.is_empty() {
        true => definitions,
        false => resolver
            .registry
            .reparse_with_infix_symbols(name, &resolver.spec_path, inherited)?
            .definitions
            .clone(),
    };
    let imports = resolver.imports(&instances, &mut Vec::new())?;
    let imported = imported_definitions(&imports, imports.links.iter(), &definitions);
    for inst in instances.iter().filter(|inst| inst.alias.is_some()) {
        declarations
            .instances
            .retain(|earlier| earlier.alias != inst.alias);
        declarations.instances.push(InstanceDecl {
            substitutions: rename_substitutions(&inst.substitutions, &imported),
            ..inst.clone()
        });
    }
    declarations.import(&imports, imports.links.iter().filter(|link| !link.local));
    declarations
        .instances
        .extend(imports.instances.iter().cloned());

    let local_links: Vec<&Link> = imports.links.iter().filter(|link| link.local).collect();
    declarations.add(
        &vars,
        &constants,
        &rename(&definitions, local_links.into_iter()),
        &operator_arities,
    );
    declarations.theorem_names.extend(theorem_names);
    Ok(())
}

/// A name a module sees through an unnamed `INSTANCE`, and the key of the
/// definition it stands for.
#[derive(Clone)]
struct Link {
    name: Arc<str>,
    key: Arc<str>,
    local: bool,
    theorem: bool,
    infix: bool,
}

/// What a module's unnamed `INSTANCE`s bring in: the names it sees, and the
/// definitions behind them under their keys.
#[derive(Default)]
struct Imports {
    links: Vec<Link>,
    scoped: DefinitionMap,
    instances: Vec<InstanceDecl>,
}

/// The number of the next instantiated copy of a module, unique in the process,
/// so the keys of two copies made by different merges (the root's and an
/// instanced module's) never collide.
static NEXT_COPY: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

struct InstanceResolver {
    registry: ModuleRegistry,
    spec_path: PathBuf,
    deferred_modules: Vec<Arc<str>>,
}

impl InstanceResolver {
    fn new(spec_path: &Path, overrides: parser::OperatorOverrides) -> Self {
        Self {
            registry: ModuleRegistry::with_overrides(overrides),
            spec_path: spec_path.to_path_buf(),
            deferred_modules: Vec::new(),
        }
    }

    fn defer(&mut self, module: &Arc<str>) {
        if !self.deferred_modules.contains(module) {
            self.deferred_modules.push(module.clone());
        }
    }

    fn imports(
        &mut self,
        instances: &[InstanceDecl],
        loading: &mut Vec<Arc<str>>,
    ) -> Result<Imports, String> {
        let mut imports = Imports::default();
        for inst in instances.iter().filter(|inst| inst.alias.is_none()) {
            if crate::stdlib::is_stdlib_module(&inst.module_name) {
                self.defer(&inst.module_name);
                continue;
            }
            let Some(instance) =
                self.instantiate(&inst.module_name, &inst.substitutions, loading)?
            else {
                continue;
            };
            imports.scoped.extend(instance.scoped);
            imports.instances.extend(instance.instances);
            imports
                .links
                .extend(instance.links.into_iter().map(|link| Link {
                    local: inst.local,
                    ..link
                }));
        }
        Ok(imports)
    }

    /// The instances module `name` declares, with those of the modules it
    /// extends, transitively, as a module's definitions see them.
    fn instances_with_extends(
        &mut self,
        name: &Arc<str>,
        visiting: &mut Vec<Arc<str>>,
    ) -> Vec<InstanceDecl> {
        if visiting.contains(name) {
            return Vec::new();
        }
        let (extends, mut instances) = match self.registry.load(name, &self.spec_path) {
            Ok(module) => (module.extends.clone(), module.instances.clone()),
            Err(_) => return Vec::new(),
        };
        visiting.push(name.clone());
        for extended in extends
            .iter()
            .filter(|extended| !crate::stdlib::is_stdlib_module(extended))
        {
            instances.extend(self.instances_with_extends(extended, visiting));
        }
        visiting.pop();
        instances
    }

    /// The constants and variables module `name` declares, with those of the
    /// modules it extends, transitively.
    fn declared_with_extends(
        &mut self,
        name: &Arc<str>,
        visiting: &mut Vec<Arc<str>>,
    ) -> Vec<Arc<str>> {
        if visiting.contains(name) {
            return Vec::new();
        }
        let (extends, mut declared) = match self.registry.load(name, &self.spec_path) {
            Ok(module) => (module.extends.clone(), declared_names(module)),
            Err(_) => return Vec::new(),
        };
        visiting.push(name.clone());
        for extended in extends
            .iter()
            .filter(|extended| !crate::stdlib::is_stdlib_module(extended))
        {
            declared.extend(self.declared_with_extends(extended, visiting));
        }
        visiting.pop();
        declared
    }

    /// Module `name` instanced with `substitutions`: the names it exports, linked
    /// to its definitions under fresh keys, together with the definitions of the
    /// modules it extends and instances, all rewritten so that every name refers
    /// to the definition in scope where it was written. `None` when the module
    /// cannot be found or read.
    fn instantiate(
        &mut self,
        name: &Arc<str>,
        substitutions: &[(Arc<str>, Expr)],
        loading: &mut Vec<Arc<str>>,
    ) -> Result<Option<Imports>, String> {
        if loading.contains(name) {
            return Err(ModuleError::CyclicDependency(name.clone()).describe(name));
        }
        let module = match self.registry.load(name, &self.spec_path) {
            Ok(module) => module,
            Err(error @ ModuleError::ParseError(_)) => return Err(error.describe(name)),
            Err(_) => {
                self.defer(name);
                return Ok(None);
            }
        };
        let (extends, instances, definitions, theorem_names, infix_symbols, defined_infix) = (
            module.extends.clone(),
            module.instances.clone(),
            module.definitions.clone(),
            module.theorem_names.clone(),
            module.infix_symbols.clone(),
            module.defined_infix_symbols.clone(),
        );
        let inherited: BTreeSet<Arc<str>> = extended_infix_symbols(
            &imported_modules(&extends, &instances),
            self,
            &mut Vec::new(),
        )
        .difference(&infix_symbols)
        .cloned()
        .collect();
        let definitions = match inherited.is_empty() {
            true => definitions,
            false => self
                .registry
                .reparse_with_infix_symbols(name, &self.spec_path, inherited)?
                .definitions
                .clone(),
        };
        let declared = self.declared_with_extends(name, &mut Vec::new());
        loading.push(name.clone());
        let mut inner = Imports::default();
        for extended in &extends {
            if crate::stdlib::is_stdlib_module(extended) {
                self.defer(extended);
            } else if let Some(instance) = self.instantiate(extended, &[], loading)? {
                inner.scoped.extend(instance.scoped);
                inner.links.extend(instance.links);
                inner.instances.extend(instance.instances);
            }
        }
        let imports = self.imports(&instances, loading)?;
        inner.scoped.extend(imports.scoped);
        inner.links.extend(imports.links);
        inner.instances.extend(imports.instances);
        loading.pop();

        let copy = NEXT_COPY.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let own_links: Vec<Link> = definitions
            .keys()
            .map(|op| Link {
                name: op.clone(),
                key: format!("{name}!{op}#{copy}").into(),
                local: false,
                theorem: theorem_names.contains(op),
                infix: defined_infix.contains(op),
            })
            .collect();
        let in_scope: Vec<&Link> = inner
            .links
            .iter()
            .filter(|link| !definitions.contains_key(&link.name))
            .chain(own_links.iter())
            .collect();
        let own_instances: Vec<(Arc<str>, &InstanceDecl)> = instances
            .iter()
            .filter(|nested| is_nested_instance(nested))
            .filter_map(|nested| {
                let inner_alias = nested.alias.as_ref()?;
                Some((format!("{name}!{inner_alias}#{copy}").into(), nested))
            })
            .collect();
        let own_paths = nested_paths(
            &instances,
            &mut |module| Some(self.instances_with_extends(module, &mut Vec::new())),
            &mut vec![name.clone()],
        );
        let renamings: Vec<(Arc<str>, Expr)> = substitutions
            .iter()
            .cloned()
            .chain(
                in_scope
                    .iter()
                    .map(|link| (link.name.clone(), Expr::Var(link.key.clone()))),
            )
            .chain(path_renames(&own_paths, |head| {
                own_instances
                    .iter()
                    .find(|(_, nested)| nested.alias.as_ref() == Some(head))
                    .map(|(key, _)| key.clone())
            }))
            .collect();
        let inherited: Vec<(Arc<str>, Expr)> = declared_substitutions(substitutions, &declared)
            .into_iter()
            .chain(
                in_scope
                    .iter()
                    .map(|link| (link.name.clone(), Expr::Var(link.key.clone()))),
            )
            .collect();
        let nested_instances = own_instances
            .iter()
            .map(|(key, nested)| InstanceDecl {
                alias: Some(key.clone()),
                ..(*nested).clone()
            })
            .chain(inner.instances)
            .map(|nested| scoped_instance(nested, &renamings, &inherited))
            .collect();
        let mut scoped = substitute_definitions(&inner.scoped, &renamings);
        let own = substitute_definitions(&definitions, &renamings);
        for link in &own_links {
            if let Some(definition) = own.get(&link.name) {
                scoped.insert(link.key.clone(), definition.clone());
            }
        }
        let instance_links = own_instances.iter().filter_map(|(key, nested)| {
            Some(Link {
                name: nested.alias.clone()?,
                key: key.clone(),
                local: false,
                theorem: false,
                infix: false,
            })
        });
        let links = in_scope
            .into_iter()
            .filter(|link| !link.local)
            .cloned()
            .chain(instance_links)
            .collect();
        Ok(Some(Imports {
            links,
            scoped,
            instances: nested_instances,
        }))
    }
}

/// Each definition `links` import into a module that does not define the name
/// itself, renamed to the key of the copy it comes from, so a `WITH` expression
/// of the module's named instances that uses it does not resolve to a definition
/// of the instanced module with the same name.
fn imported_definitions<'a>(
    imports: &Imports,
    links: impl Iterator<Item = &'a Link>,
    own: &DefinitionMap,
) -> Vec<(Arc<str>, Expr)> {
    links
        .filter(|link| imports.scoped.contains_key(&link.key) && !own.contains_key(&link.name))
        .map(|link| (link.name.clone(), Expr::Var(link.key.clone())))
        .collect()
}

fn rename_substitutions(
    substitutions: &[(Arc<str>, Expr)],
    renamings: &[(Arc<str>, Expr)],
) -> Vec<(Arc<str>, Expr)> {
    substitutions
        .iter()
        .map(|(target, expr)| (target.clone(), substitute_expr(expr, renamings)))
        .collect()
}

/// `definitions` of the instance `alias` with each definition also under its
/// [`instance_key`], and every reference to it in the definitions renamed to
/// that key: a constant, bound variable or definition of the caller with the same
/// name then cannot stand in for the instance's definition, nor the instance's
/// for a name of the caller that a `WITH` expression uses.
fn scope_definitions(
    alias: &Arc<str>,
    definitions: &DefinitionMap,
    declared: &[Arc<str>],
) -> DefinitionMap {
    let keys: Vec<(Arc<str>, Arc<str>)> = definitions
        .keys()
        .map(|name| (name.clone(), instance_key(alias, name)))
        .collect();
    let renamings = definition_renamings(
        keys.iter()
            .map(|(name, key)| (name.clone(), Expr::Var(key.clone()))),
        declared,
    );
    let mut scoped = substitute_definitions(definitions, &renamings);
    for (name, key) in keys {
        if let Some(definition) = scoped.get(&name).cloned() {
            scoped.insert(key, definition);
        }
    }
    scoped
}

/// `renamings` of definitions by name, each for the identifier and for the infix
/// operator of that name, except an identifier `declared` as a variable or
/// constant, which then names that and the definition is the infix operator.
fn definition_renamings(
    renamings: impl Iterator<Item = (Arc<str>, Expr)>,
    declared: &[Arc<str>],
) -> Vec<(Arc<str>, Expr)> {
    renamings
        .flat_map(|(name, renaming)| {
            let infix = (crate::ast::infix_key(&name), renaming.clone());
            let identifier = (!declared.contains(&name)).then_some((name, renaming));
            identifier.into_iter().chain([infix])
        })
        .collect()
}

fn declared_names(module: &Spec) -> Vec<Arc<str>> {
    module
        .constants
        .iter()
        .chain(module.vars.iter())
        .cloned()
        .collect()
}

/// `nested`, a named instance declared in an instanced module, with the
/// instance's `renamings` applied to its `WITH` expressions, and the instance's
/// substitutions `inherited` for the names it leaves to the implicit
/// substitution, which refer to the instanced module's.
fn scoped_instance(
    nested: InstanceDecl,
    renamings: &[(Arc<str>, Expr)],
    inherited: &[(Arc<str>, Expr)],
) -> InstanceDecl {
    let explicit: Vec<(Arc<str>, Expr)> = nested
        .substitutions
        .iter()
        .map(|(target, expr)| (target.clone(), substitute_expr(expr, renamings)))
        .collect();
    let implicit = inherited
        .iter()
        .filter(|(target, _)| !explicit.iter().any(|(own, _)| own == target))
        .cloned();
    let substitutions = explicit.iter().cloned().chain(implicit).collect();
    InstanceDecl {
        substitutions,
        local: false,
        ..nested
    }
}

fn rename<'a>(definitions: &DefinitionMap, links: impl Iterator<Item = &'a Link>) -> DefinitionMap {
    let renamings: Vec<(Arc<str>, Expr)> = links
        .filter(|link| !definitions.contains_key(&link.name))
        .flat_map(|link| {
            let identifier = (link.name.clone(), Expr::Var(link.key.clone()));
            let infix = link.infix.then(|| {
                (
                    crate::ast::infix_key(&link.name),
                    Expr::Var(link.key.clone()),
                )
            });
            std::iter::once(identifier).chain(infix)
        })
        .collect();
    substitute_definitions(definitions, &renamings)
}

/// `definitions` with `substitutions` applied to each body, except for the names
/// its parameters bind.
fn substitute_definitions(
    definitions: &DefinitionMap,
    substitutions: &[(Arc<str>, Expr)],
) -> DefinitionMap {
    if substitutions.is_empty() {
        return definitions.clone();
    }
    definitions
        .iter()
        .map(|(name, (params, body))| {
            let free: Vec<(Arc<str>, Expr)> = substitutions
                .iter()
                .filter(|(target, _)| !params.contains(target))
                .cloned()
                .collect();
            let body = substitute_expr(body, &free);
            (name.clone(), (params.clone(), Arc::new(body)))
        })
        .collect()
}

type InstanceVars = BTreeMap<Arc<str>, Vec<Arc<str>>>;
pub type InstanceResolution = (
    BTreeMap<Arc<str>, Definitions>,
    ParameterizedInstances,
    InstanceVars,
);

/// The name under which `inner`, a named instance declared in a module, is
/// resolved when that module is instanced as `outer`: `I!J` for `J` in the
/// module of `I == INSTANCE M`.
fn nested_alias(outer: &Arc<str>, inner: &Arc<str>) -> Arc<str> {
    format!("{outer}!{inner}").into()
}

/// Every path by which a module whose named instances are `instances` refers
/// to one of them or to theirs in turn, `J`, `J!K`, ..., with the instance it
/// starts from; `lookup` gives the named instances of a module, and `enclosing`
/// the modules the path is already inside of.
fn nested_paths(
    instances: &[InstanceDecl],
    lookup: &mut dyn FnMut(&Arc<str>) -> Option<Vec<InstanceDecl>>,
    enclosing: &mut Vec<Arc<str>>,
) -> Vec<(Arc<str>, Arc<str>)> {
    let mut paths = Vec::new();
    for nested in instances.iter().filter(|nested| is_nested_instance(nested)) {
        let Some(head) = nested.alias.as_ref() else {
            continue;
        };
        paths.push((head.clone(), head.clone()));
        if enclosing.contains(&nested.module_name) {
            continue;
        }
        let Some(inner) = lookup(&nested.module_name) else {
            continue;
        };
        enclosing.push(nested.module_name.clone());
        for (_, path) in nested_paths(&inner, lookup, enclosing) {
            paths.push((head.clone(), format!("{head}!{path}").into()));
        }
        enclosing.pop();
    }
    paths
}

/// Each of `paths` renamed to start from the alias `alias_of` gives the
/// instance it starts from, so `J!K` follows `J` to `I!J!K`.
fn path_renames(
    paths: &[(Arc<str>, Arc<str>)],
    alias_of: impl Fn(&Arc<str>) -> Option<Arc<str>>,
) -> Vec<(Arc<str>, Expr)> {
    paths
        .iter()
        .filter_map(|(head, path)| {
            let alias = alias_of(head)?;
            let rest = &path[head.len()..];
            Some((path.clone(), Expr::Var(format!("{alias}{rest}").into())))
        })
        .collect()
}

/// The substitutions of `substitutions` for names in `declared`.
fn declared_substitutions(
    substitutions: &[(Arc<str>, Expr)],
    declared: &[Arc<str>],
) -> Vec<(Arc<str>, Expr)> {
    substitutions
        .iter()
        .filter(|(target, _)| declared.contains(target))
        .cloned()
        .collect()
}

/// A named instance without parameters of a user module, resolved per instance
/// of the module that declares it; a standard module has no definitions to
/// instance.
fn is_nested_instance(nested: &InstanceDecl) -> bool {
    nested.alias.is_some()
        && nested.params.is_empty()
        && !crate::stdlib::is_stdlib_module(&nested.module_name)
}

/// The named instances `J == INSTANCE N WITH ...` without parameters declared in
/// `module`, the module of the named instance `inst`, as instances of their own
/// under `I!J`: with `inst`'s substitutions for the names `module`
/// declares applied to their `WITH` expressions, and inherited for the names
/// they leave to the implicit substitution, which refer to `module`'s. Those of
/// an unnamed instance are found by [`merge_extended_declarations`], which
/// scopes each copy of the module.
pub fn declared_instances(
    inst: &InstanceDecl,
    module: &Spec,
    registry: &ModuleRegistry,
) -> Vec<InstanceDecl> {
    let Some(outer) = inst.alias.as_ref() else {
        return Vec::new();
    };
    let inherited = declared_substitutions(&inst.substitutions, &declared_names(module));
    let paths = nested_paths(
        &module.instances,
        &mut |name| registry.get(name).map(|loaded| loaded.instances.clone()),
        &mut vec![inst.module_name.clone()],
    );
    let own_definitions = definition_renamings(
        module.definitions.keys().map(|name| {
            let qualified =
                Expr::QualifiedCall(Box::new(Expr::Var(outer.clone())), name.clone(), Vec::new());
            (name.clone(), qualified)
        }),
        &declared_names(module),
    );
    let renamings: Vec<(Arc<str>, Expr)> = inherited
        .iter()
        .cloned()
        .chain(path_renames(&paths, |head| Some(nested_alias(outer, head))))
        .chain(own_definitions.iter().cloned())
        .collect();
    let inherited: Vec<(Arc<str>, Expr)> = inherited.into_iter().chain(own_definitions).collect();
    module
        .instances
        .iter()
        .filter(|nested| is_nested_instance(nested))
        .filter_map(|nested| {
            let inner = nested.alias.as_ref()?;
            let scoped = InstanceDecl {
                alias: Some(nested_alias(outer, inner)),
                ..nested.clone()
            };
            Some(scoped_instance(scoped, &renamings, &inherited))
        })
        .collect()
}

pub fn resolve_instances(
    spec: &Spec,
    registry: &ModuleRegistry,
) -> std::result::Result<InstanceResolution, ModuleError> {
    resolve_instance_list(&spec.instances, registry)
}

/// [`resolve_instances`] for `instances`, which may include the ones
/// [`declared_instances`] finds in instanced modules. A substitution applies
/// only to a name the module declares, and the named instances a module
/// declares are renamed in its definitions to the aliases they resolve under.
pub fn resolve_instance_list(
    instances: &[InstanceDecl],
    registry: &ModuleRegistry,
) -> std::result::Result<InstanceResolution, ModuleError> {
    let mut resolved = BTreeMap::new();
    let mut parameterized = BTreeMap::new();
    let mut instance_vars = BTreeMap::new();

    for inst in instances {
        let alias = match &inst.alias {
            Some(a) => a.clone(),
            None => inst.module_name.clone(),
        };

        if let Some(module) = registry.get(&inst.module_name) {
            if inst.params.is_empty() {
                let renames = match &inst.alias {
                    Some(outer) => {
                        let paths = nested_paths(
                            &module.instances,
                            &mut |name| registry.get(name).map(|loaded| loaded.instances.clone()),
                            &mut vec![inst.module_name.clone()],
                        );
                        path_renames(&paths, |head| Some(nested_alias(outer, head)))
                    }
                    None => Vec::new(),
                };
                let mut substitutions =
                    declared_substitutions(&inst.substitutions, &declared_names(module));
                substitutions.extend(renames);
                let scoped =
                    scope_definitions(&alias, &module.definitions, &declared_names(module));
                let substituted = apply_substitutions(&scoped, &substitutions);
                resolved.insert(alias.clone(), substituted);
                instance_vars.insert(alias, module.vars.clone());
            } else {
                let module_defs =
                    scope_definitions(&alias, &module.definitions, &declared_names(module))
                        .into_iter()
                        .filter(|(name, _)| !module.definitions.contains_key(name))
                        .collect();
                parameterized.insert(
                    alias,
                    ParameterizedInstance {
                        params: inst.params.clone(),
                        module_defs,
                        substitutions: inst.substitutions.clone(),
                    },
                );
            }
        }
    }

    Ok((resolved, parameterized, instance_vars))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Expr, Value};
    use std::io::Write;

    fn var(name: &str) -> Arc<str> {
        Arc::from(name)
    }

    fn var_expr(name: &str) -> Expr {
        Expr::Var(var(name))
    }

    fn lit_int(n: i64) -> Expr {
        Expr::Lit(Value::Int(n))
    }

    #[test]
    fn registry_new_is_empty() {
        let reg = ModuleRegistry::new();
        assert!(reg.get("anything").is_none());
    }

    #[test]
    fn registry_default_is_empty() {
        let reg = ModuleRegistry::default();
        assert!(reg.get("anything").is_none());
    }

    #[test]
    fn load_nonexistent_module() {
        let mut reg = ModuleRegistry::new();
        let result = reg.load("NonExistentModule", Path::new("/tmp/fake.tla"));
        assert!(matches!(result, Err(ModuleError::NotFound(_))));
    }

    #[test]
    fn load_and_cache_module() {
        let dir = std::env::temp_dir().join("tlc_test_load_cache");
        let _ = std::fs::create_dir_all(&dir);
        let tla_path = dir.join("TestMod.tla");
        let mut f = std::fs::File::create(&tla_path).expect("create file");
        writeln!(f, "---- MODULE TestMod ----").ok();
        writeln!(f, "VARIABLES x").ok();
        writeln!(f, "Init == x = 0").ok();
        writeln!(f, "Next == x' = x + 1").ok();
        writeln!(f, "====").ok();
        drop(f);

        let base = dir.join("base.tla");
        let mut reg = ModuleRegistry::new();
        let spec1 = reg.load("TestMod", &base);
        assert!(spec1.is_ok());
        assert_eq!(spec1.unwrap().vars.len(), 1);

        let spec2 = reg.get("TestMod");
        assert!(spec2.is_some());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn search_path_resolution() {
        let dir = std::env::temp_dir().join("tlc_test_search_path");
        let search_dir = dir.join("libs");
        let _ = std::fs::create_dir_all(&search_dir);
        let tla_path = search_dir.join("SearchMod.tla");
        let mut f = std::fs::File::create(&tla_path).expect("create file");
        writeln!(f, "---- MODULE SearchMod ----").ok();
        writeln!(f, "VARIABLES y").ok();
        writeln!(f, "Init == y = 1").ok();
        writeln!(f, "Next == y' = y").ok();
        writeln!(f, "====").ok();
        drop(f);

        let mut reg = ModuleRegistry::new();
        reg.add_search_path(search_dir);
        let result = reg.load("SearchMod", Path::new("/tmp/other.tla"));
        assert!(result.is_ok());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_module_definition_that_fails_to_parse_is_recorded_with_its_file() {
        let dir = std::env::temp_dir().join("tlc_test_module_unparsed_definition");
        let _ = std::fs::create_dir_all(&dir);
        let tla_path = dir.join("BrokenDef.tla");
        std::fs::write(
            &tla_path,
            "---- MODULE BrokenDef ----\nGood == 1\nBad == [a/b |-> 1]\n====\n",
        )
        .expect("write module");

        let mut reg = ModuleRegistry::new();
        let loaded = reg
            .load("BrokenDef", &dir.join("base.tla"))
            .map(|module| module.unparsed_definition("Bad").cloned());
        let _ = std::fs::remove_dir_all(&dir);

        let bad = match loaded {
            Ok(Some(bad)) => bad,
            Ok(None) => panic!("`Bad` should be recorded as unparsed"),
            Err(error) => panic!("the module should load: {error:?}"),
        };
        let file = tla_path.display().to_string();
        assert_eq!(bad.file.as_deref(), Some(file.as_str()));
        assert_eq!((bad.line, bad.column), (3, 13));
    }

    #[test]
    fn a_module_that_does_not_parse_reports_its_file_and_line() {
        let dir = std::env::temp_dir().join("tlc_test_module_parse_error");
        let _ = std::fs::create_dir_all(&dir);
        let tla_path = dir.join("Garbage.tla");
        std::fs::write(
            &tla_path,
            "---- MODULE Garbage ----\nthis is not TLA+\nGood == 1\n====\n",
        )
        .expect("write module");

        let base = dir.join("base.tla");
        let mut reg = ModuleRegistry::new();
        let first = reg.load("Garbage", &base).map(|_| ());
        let second = reg.load("Garbage", &base).map(|_| ());
        let _ = std::fs::remove_dir_all(&dir);

        let expected_location = format!("{}:2:6", tla_path.display());
        match first {
            Err(ModuleError::ParseError(message)) => {
                assert!(message.starts_with(&expected_location), "{message}");
            }
            other => panic!("expected a parse error, got {other:?}"),
        }
        assert!(
            matches!(second, Err(ModuleError::ParseError(_))),
            "loading again after a parse error must not report a cycle: {second:?}"
        );
    }

    #[test]
    fn cyclic_dependency_detected() {
        let mut reg = ModuleRegistry::new();
        reg.loading_stack.push(var("CyclicMod"));
        let result = reg.load("CyclicMod", Path::new("/tmp/fake.tla"));
        assert!(matches!(result, Err(ModuleError::CyclicDependency(_))));
        reg.loading_stack.pop();
    }

    #[test]
    fn resolve_instances_static_and_parameterized() {
        use crate::ast::InstanceDecl;

        let mut module_defs: Definitions = BTreeMap::new();
        module_defs.insert(
            var("Op"),
            (
                vec![],
                Expr::Add(Box::new(var_expr("N")), Box::new(lit_int(1))).into(),
            ),
        );
        module_defs.insert(
            var("Helper"),
            (
                vec![var("x")],
                Expr::Mul(Box::new(var_expr("x")), Box::new(var_expr("N"))).into(),
            ),
        );

        let module_spec = Spec {
            vars: vec![],
            constants: vec![var("N")],
            extends: vec![],
            definitions: module_defs,
            assumes: vec![],
            instances: vec![],
            init: None,
            next: None,
            invariants: vec![],
            invariant_names: vec![],
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_infix_symbols: Default::default(),
            defined_infix_symbols: Default::default(),
            operator_arities: Default::default(),
        };

        let mut registry = ModuleRegistry::new();
        registry.modules.insert(Arc::from("TestMod"), module_spec);

        let spec = Spec {
            vars: vec![var("x")],
            constants: vec![],
            extends: vec![],
            definitions: BTreeMap::new(),
            assumes: vec![],
            instances: vec![
                InstanceDecl {
                    alias: Some(Arc::from("S")),
                    params: vec![],
                    module_name: Arc::from("TestMod"),
                    substitutions: vec![(var("N"), lit_int(5))],
                    local: false,
                },
                InstanceDecl {
                    alias: Some(Arc::from("P")),
                    params: vec![var("n")],
                    module_name: Arc::from("TestMod"),
                    substitutions: vec![(var("N"), var_expr("n"))],
                    local: false,
                },
            ],
            init: None,
            next: None,
            invariants: vec![],
            invariant_names: vec![],
            fairness: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constant_substitutions: Vec::new(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_infix_symbols: Default::default(),
            defined_infix_symbols: Default::default(),
            operator_arities: Default::default(),
        };

        let (resolved, parameterized, instance_vars) = resolve_instances(&spec, &registry).unwrap();

        assert_eq!(resolved.len(), 1);
        let s_defs = resolved.get(&Arc::from("S") as &Arc<str>).unwrap();
        let (_, op_body) = s_defs.get(&var("Op")).unwrap();
        assert_eq!(
            **op_body,
            Expr::Add(Box::new(lit_int(5)), Box::new(lit_int(1)))
        );
        let (params, helper_body) = s_defs.get(&var("Helper")).unwrap();
        assert_eq!(params, &vec![var("x")]);
        assert_eq!(
            **helper_body,
            Expr::Mul(Box::new(var_expr("x")), Box::new(lit_int(5)))
        );

        assert_eq!(
            instance_vars.get(&Arc::from("S") as &Arc<str>),
            Some(&Vec::new())
        );

        assert_eq!(parameterized.len(), 1);
        let p_inst = parameterized.get(&Arc::from("P") as &Arc<str>).unwrap();
        assert_eq!(p_inst.params, vec![var("n")]);
        assert_eq!(p_inst.substitutions.len(), 1);
    }
}
