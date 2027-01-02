use indexmap::IndexMap;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::marker::PhantomData;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

use crate::ast::{
    DefinitionMap, Expr, InstanceDecl, Selection, SlashUses, Spec, UnparsedDefinition, infix_key,
    infix_symbol, instance_key, name_shown,
};
use crate::eval::{Definitions, ParameterizedInstance, ParameterizedInstances, Use};
use crate::parser;
use crate::standard_operators::STANDARD_INFIX_OPERATORS;
use crate::substitution::{
    InstanceAbstraction, InstanceNames, apply_instance_substitutions, apply_shared_substitutions,
    substitute_expr,
};

/// Standard modules that ship in tla2tools.jar as TLA+ text rather than as
/// built-in operators, served when no file of that name is found. An operator
/// tla-rs does not implement fails with an assertion naming it.
const STANDARD_MODULE_SOURCES: [(&str, &str); 6] = [
    ("TLCExt", include_str!("standard_modules/TLCExt.tla")),
    (
        "Randomization",
        include_str!("standard_modules/Randomization.tla"),
    ),
    ("Json", include_str!("standard_modules/Json.tla")),
    ("Toolbox", include_str!("standard_modules/Toolbox.tla")),
    ("Reals", include_str!("standard_modules/Reals.tla")),
    ("RealTime", include_str!("standard_modules/RealTime.tla")),
];

/// The CommunityModules (MIT, `community_modules/LICENSE`) that TLC loads from
/// its classpath, as published, served when no file of that name is found and
/// after the tla2tools.jar modules (`Json` is tla2tools.jar's). The operators
/// TLC evaluates only through a Java override that tla-rs lacks fail when
/// evaluated (`ast::CommunityOperator::Unsupported`).
const COMMUNITY_MODULE_SOURCES: [(&str, &str); 27] = [
    ("BagsExt", include_str!("community_modules/BagsExt.tla")),
    ("CBOR", include_str!("community_modules/CBOR.tla")),
    (
        "Combinatorics",
        include_str!("community_modules/Combinatorics.tla"),
    ),
    ("CSV", include_str!("community_modules/CSV.tla")),
    (
        "DifferentialEquations",
        include_str!("community_modules/DifferentialEquations.tla"),
    ),
    (
        "DyadicRationals",
        include_str!("community_modules/DyadicRationals.tla"),
    ),
    (
        "FiniteSetsExt",
        include_str!("community_modules/FiniteSetsExt.tla"),
    ),
    (
        "FiniteSetsExtTheorems",
        include_str!("community_modules/FiniteSetsExtTheorems.tla"),
    ),
    ("Folds", include_str!("community_modules/Folds.tla")),
    (
        "FoldsTheorems",
        include_str!("community_modules/FoldsTheorems.tla"),
    ),
    ("Functions", include_str!("community_modules/Functions.tla")),
    (
        "FunctionTheorems",
        include_str!("community_modules/FunctionTheorems.tla"),
    ),
    ("Graphs", include_str!("community_modules/Graphs.tla")),
    (
        "GraphTheorems",
        include_str!("community_modules/GraphTheorems.tla"),
    ),
    ("GraphViz", include_str!("community_modules/GraphViz.tla")),
    ("HTML", include_str!("community_modules/HTML.tla")),
    ("IOUtils", include_str!("community_modules/IOUtils.tla")),
    ("Quorum", include_str!("community_modules/Quorum.tla")),
    (
        "QuorumTheorems",
        include_str!("community_modules/QuorumTheorems.tla"),
    ),
    ("Relation", include_str!("community_modules/Relation.tla")),
    (
        "SequencesExt",
        include_str!("community_modules/SequencesExt.tla"),
    ),
    (
        "SequencesExtTheorems",
        include_str!("community_modules/SequencesExtTheorems.tla"),
    ),
    ("ShiViz", include_str!("community_modules/ShiViz.tla")),
    (
        "Statistics",
        include_str!("community_modules/Statistics.tla"),
    ),
    ("SVG", include_str!("community_modules/SVG.tla")),
    (
        "UndirectedGraphs",
        include_str!("community_modules/UndirectedGraphs.tla"),
    ),
    (
        "VectorClocks",
        include_str!("community_modules/VectorClocks.tla"),
    ),
];

const STANDARD_MODULE_DIR: &str = "<standard module>";

fn shipped_module_sources() -> impl Iterator<Item = &'static (&'static str, &'static str)> {
    STANDARD_MODULE_SOURCES
        .iter()
        .chain(crate::stdlib::STANDARD_SOURCES.iter())
        .chain(COMMUNITY_MODULE_SOURCES.iter())
}

fn standard_module_source(path: &Path) -> Option<&'static str> {
    if path.parent() != Some(Path::new(STANDARD_MODULE_DIR)) {
        return None;
    }
    let name = path.file_stem()?.to_str()?;
    shipped_module_sources()
        .find(|(module, _)| *module == name)
        .map(|(_, source)| *source)
}

/// The root file of a module path: the file itself, or for a module written
/// after the root module, named by the root's path followed by `Name.tla`, the
/// root's path.
fn root_file(path: &Path) -> &Path {
    path.parent()
        .filter(|parent| parent.is_file())
        .unwrap_or(path)
}

/// A root file's text with the modules written after its root module
/// ([`crate::lexer::trailing_modules`]), read and listed once per registry.
struct TrailingFile {
    content: String,
    modules: Vec<(Arc<str>, usize)>,
}

impl TrailingFile {
    fn read(root_path: &Path) -> Option<Self> {
        let content = crate::source::read_module(root_path).ok()?;
        let modules = crate::lexer::trailing_modules(&content);
        Some(Self { content, modules })
    }

    fn header(&self, name: &str) -> Option<usize> {
        self.modules
            .iter()
            .find(|(module, _)| &**module == name)
            .map(|(_, start)| *start)
    }

    /// The text of module `name` with everything before its header blanked
    /// byte for byte and line for line, so that its spans and error lines are
    /// those of the file.
    fn source(&self, name: &str) -> Option<String> {
        let start = self.header(name)?;
        let blanked: String = self.content[..start]
            .bytes()
            .map(|byte| match byte {
                b'\n' => '\n',
                _ => ' ',
            })
            .collect();
        Some(blanked + &self.content[start..])
    }
}

/// A module's text parsed with the cfg's operator substitutions and the infix
/// symbols it inherits.
struct ParsedSource {
    source: String,
    overrides: parser::OperatorOverrides,
    symbols: BTreeSet<Arc<str>>,
    selections: BTreeSet<Selection>,
    parsed: Result<ParsedModule, parser::ParseError>,
}

/// The names that importing modules brings into scope
/// ([`ModuleRegistry::imported_names`]).
#[derive(Debug, Clone, Default)]
struct ScopeNames {
    variables: BTreeSet<Arc<str>>,
    constants: BTreeSet<Arc<str>>,
    definitions: BTreeSet<Arc<str>>,
    instances: Vec<InstanceDecl>,
    /// The module that writes each name or has it from an unnamed `INSTANCE`, for those that
    /// `EXTENDS` brings.
    origins: BTreeMap<Arc<str>, Arc<str>>,
    /// The instances that have the name of one of `instances` which came first, and are of another
    /// module. SANY sees what these show too.
    later_instances: Vec<InstanceDecl>,
    /// Whether there can be more: a module is not found.
    is_partial: bool,
}

impl ScopeNames {
    fn contains(&self, name: &Arc<str>) -> bool {
        self.variables.contains(name)
            || self.constants.contains(name)
            || self.definitions.contains(name)
            || declares_instance(&self.instances, name)
    }

    fn names(&self) -> impl Iterator<Item = &Arc<str>> {
        let instances = self.instances.iter();
        self.variables
            .iter()
            .chain(&self.constants)
            .chain(&self.definitions)
            .chain(instances.filter_map(|inst| inst.alias.as_ref()))
    }

    /// Notes `module` as the origin of the names that have none.
    fn originate_in(&mut self, module: &Arc<str>) {
        let names: Vec<Arc<str>> = self.names().cloned().collect();
        for name in names {
            self.origins.entry(name).or_insert_with(|| module.clone());
        }
    }

    /// Leaves out the definitions of `names`.
    fn forget(&mut self, names: &BTreeSet<Arc<str>>) {
        self.definitions.retain(|name| !names.contains(name));
        self.instances.retain(|inst| {
            inst.alias
                .as_ref()
                .is_none_or(|alias| !names.contains(alias))
        });
    }

    fn include(&mut self, other: &ScopeNames) {
        self.variables.extend(other.variables.iter().cloned());
        self.constants.extend(other.constants.iter().cloned());
        for (name, origin) in &other.origins {
            let known = self.origins.entry(name.clone());
            known.or_insert_with(|| origin.clone());
        }
        self.include_definitions(other);
    }

    /// Adds the definitions of `other`, named instances among them, without its
    /// variables and constants.
    fn include_definitions(&mut self, other: &ScopeNames) {
        self.is_partial |= other.is_partial;
        self.definitions.extend(other.definitions.iter().cloned());
        for inst in other.instances.iter().chain(&other.later_instances) {
            match self.instances.iter().find(|own| own.alias == inst.alias) {
                None => self.instances.push(inst.clone()),
                Some(own) if own.module_name == inst.module_name => {}
                Some(_) => self.later_instances.push(inst.clone()),
            }
        }
    }
}

/// What a module and those it extends declare.
#[derive(Debug, Default)]
struct DeclaredNames {
    variables: BTreeSet<Arc<str>>,
    constants: BTreeSet<Arc<str>>,
}

fn is_identifier(name: &str) -> bool {
    name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Whether `symbol` is that of an infix operator as a module writes it, `##` or `preceq`, and not
/// a name that the parser made of one.
fn is_written_infix(symbol: &str) -> bool {
    let is_letter = |c: char| c.is_ascii_alphabetic();
    symbol.chars().all(is_letter)
        || !symbol.contains(|c: char| c.is_ascii_alphanumeric() || c == '_')
}

/// Whether one of `instances` is named `name`.
fn declares_instance(instances: &[InstanceDecl], name: &Arc<str>) -> bool {
    instances
        .iter()
        .any(|inst| inst.alias.as_ref() == Some(name))
}

/// The module `name` of a parsed file: the outermost one, or the nested one that
/// a path `M!N` names.
fn nested_module((spec, warnings): ParsedModule, name: &str) -> Option<ParsedModule> {
    let nested = name.split('!').skip(1).try_fold(spec, |module, inner| {
        module
            .nested_modules
            .get(inner)
            .map(|nested| nested.as_ref().clone())
    })?;
    Some((nested, warnings))
}

/// A module as [`parser::parse_with_infix_symbols`] returns it, with the
/// warnings of its parse.
type ParsedModule = (Spec, Vec<crate::span::Spanned<String>>);

thread_local! {
    static PARSED_SOURCES: RefCell<Vec<ParsedSource>> = const { RefCell::new(Vec::new()) };
    static SHARING_SCOPES: Cell<usize> = const { Cell::new(0) };
}

const PARSED_SOURCES_CAPACITY: usize = 64;

/// The span of one check on this thread, from the root's merged declarations
/// to the loads of `prepare_spec`: while one is alive, [`parse_module_source`]
/// keeps what it parses, so each module of the check is parsed once; when the
/// outermost one ends, the parses are dropped, so none outlives its check.
pub struct SharedModuleParses(PhantomData<Rc<()>>);

impl SharedModuleParses {
    pub fn begin() -> Self {
        SHARING_SCOPES.with(|scopes| scopes.set(scopes.get() + 1));
        SharedModuleParses(PhantomData)
    }
}

impl Drop for SharedModuleParses {
    fn drop(&mut self) {
        let remaining = SHARING_SCOPES.with(|scopes| {
            let remaining = scopes.get().saturating_sub(1);
            scopes.set(remaining);
            remaining
        });
        if remaining == 0 {
            PARSED_SOURCES.with(|cache| *cache.borrow_mut() = Vec::new());
        }
    }
}

/// `run` within a [`SharedModuleParses`].
pub fn sharing_module_parses<T>(run: impl FnOnce() -> T) -> T {
    let module_parses = SharedModuleParses::begin();
    let result = run();
    drop(module_parses);
    result
}

/// [`parser::parse_with_infix_symbols`] of a module's `source`, remembered
/// while a [`SharedModuleParses`] is alive, so that each module of a check is
/// parsed once, although the root's merged declarations, the modules it
/// extends and the modules it instances each load it with their own
/// [`ModuleRegistry`]. A parse depends only on the text, the substitutions and
/// the symbols, which key the entry, so an edited file is parsed again; the
/// table is emptied when it reaches its capacity.
fn parse_module_source(
    source: &str,
    overrides: &parser::OperatorOverrides,
    symbols: &BTreeSet<Arc<str>>,
    selections: &BTreeSet<Selection>,
) -> Result<ParsedModule, parser::ParseError> {
    let parse = || parser::parse_module(source, overrides, symbols, selections);
    if SHARING_SCOPES.with(Cell::get) == 0 {
        return parse();
    }
    let known = PARSED_SOURCES.with(|cache| {
        cache
            .borrow()
            .iter()
            .find(|entry| {
                entry.source == source
                    && entry.overrides == *overrides
                    && entry.symbols == *symbols
                    && entry.selections == *selections
            })
            .map(|entry| entry.parsed.clone())
    });
    if let Some(parsed) = known {
        return parsed;
    }
    let parsed = parse();
    PARSED_SOURCES.with(|cache| {
        let mut cache = cache.borrow_mut();
        if cache.len() >= PARSED_SOURCES_CAPACITY {
            cache.clear();
        }
        cache.push(ParsedSource {
            source: source.to_string(),
            overrides: overrides.clone(),
            symbols: symbols.clone(),
            selections: selections.clone(),
            parsed: parsed.clone(),
        });
    });
    parsed
}

fn describe_circle(circle: &[Arc<str>]) -> String {
    format!("cyclic module dependency: {}", circle.join(" -> "))
}

#[derive(Debug, Clone)]
pub enum ModuleError {
    NotFound(Arc<str>),
    ParseError(String),
    /// The modules of a cycle in the order they import each other, by `EXTENDS`
    /// or `INSTANCE`, the first repeated at the end.
    CyclicDependency(Vec<Arc<str>>),
    IoError(String),
}

impl ModuleError {
    /// The cycle closed by importing `module` from the last of `importing`, the
    /// modules being imported, outermost first, `module` among them.
    pub fn cycle(importing: &[Arc<str>], module: &Arc<str>) -> Self {
        let cycle = importing
            .iter()
            .skip_while(|importer| *importer != module)
            .chain(std::iter::once(module))
            .cloned()
            .collect();
        ModuleError::CyclicDependency(cycle)
    }

    pub fn describe(&self, module: &str) -> String {
        match self {
            ModuleError::ParseError(message) => {
                format!("parse error in module {module}: {message}")
            }
            ModuleError::NotFound(_) => {
                format!("module {module} not found (no file {module}.tla in spec directory)")
            }
            ModuleError::CyclicDependency(cycle) => describe_circle(cycle),
            ModuleError::IoError(message) => {
                format!("I/O error loading module {module}: {message}")
            }
        }
    }
}

pub struct ModuleRegistry {
    modules: BTreeMap<Arc<str>, Spec>,
    /// The modules being read, each for the one before it.
    loading: Vec<Arc<str>>,
    /// The first circle of modules found. No other module is read after it, because each path
    /// through the circle would read them again.
    circle: Option<ModuleError>,
    /// The modules being given the infix symbols they import.
    reparsing: Vec<Arc<str>>,
    search_paths: Vec<PathBuf>,
    overrides: parser::OperatorOverrides,
    selections: BTreeSet<Selection>,
    has_side_effect: bool,
    /// The [`crate::ast::selected_operator_key`]s of the root module.
    selected_operators: BTreeSet<Arc<str>>,
    written: BTreeMap<Arc<str>, WrittenDefinitions>,
    trailing_files: RefCell<BTreeMap<PathBuf, Option<Arc<TrailingFile>>>>,
    outlines: BTreeMap<Arc<str>, Arc<Outline>>,
    exported: BTreeMap<Arc<str>, Arc<ScopeNames>>,
    declared: BTreeMap<Arc<str>, Arc<DeclaredNames>>,
    symbols: BTreeMap<Arc<str>, Arc<ShownSymbols>>,
    /// Whether each module asked for is another one than the known one
    /// ([`ModuleRegistry::is_replaced`]).
    replaced: RefCell<BTreeMap<Arc<str>, bool>>,
}

/// The modules a module extends, each by the path it is found at, and the names
/// of those nested in it.
struct Outline {
    extends: Vec<Arc<str>>,
    nested: BTreeSet<Arc<str>>,
}

/// The definitions of a loaded module that a cfg substitution replaces, as an
/// instance of the module reaches them through `I!Op` (see
/// [`ModuleRegistry::record_written`]).
#[derive(Debug, Clone, Default)]
pub struct WrittenDefinitions {
    /// Through `I` of a `LET I == INSTANCE`.
    pub let_instance: DefinitionMap,
    /// Through `I` of any other named instance: the definitions only a
    /// substitution without a module replaces, which TLC applies to the names
    /// the root module looks up, not to the definitions an instance copies.
    pub named_instance: DefinitionMap,
}

impl ModuleRegistry {
    pub fn new() -> Self {
        Self::with_overrides(parser::OperatorOverrides::new())
    }

    /// A registry that parses each module with the cfg's operator substitutions.
    pub fn with_overrides(overrides: parser::OperatorOverrides) -> Self {
        Self {
            modules: BTreeMap::new(),
            loading: Vec::new(),
            circle: None,
            reparsing: Vec::new(),
            search_paths: Vec::new(),
            overrides,
            selections: BTreeSet::new(),
            has_side_effect: false,
            selected_operators: BTreeSet::new(),
            written: BTreeMap::new(),
            trailing_files: RefCell::new(BTreeMap::new()),
            outlines: BTreeMap::new(),
            exported: BTreeMap::new(),
            declared: BTreeMap::new(),
            symbols: BTreeMap::new(),
            replaced: RefCell::new(BTreeMap::new()),
        }
    }

    /// A registry that parses each module as one of the modules of `spec`.
    pub(crate) fn for_spec(spec: &Spec) -> Self {
        Self {
            has_side_effect: spec.has_side_effect(),
            selected_operators: (spec.infix_symbols.iter())
                .filter(|key| key.starts_with('!'))
                .cloned()
                .collect(),
            ..Self::with_overrides(spec.operator_overrides.clone())
                .with_selections(spec.selections.keys().cloned().collect())
        }
    }

    /// This registry, parsing each module with the subexpression names that
    /// `selections` request of the definitions it defines.
    pub fn with_selections(self, selections: BTreeSet<Selection>) -> Self {
        Self { selections, ..self }
    }

    /// The subexpression names the loaded modules request of definitions they
    /// do not define.
    fn requested_selections(&self) -> impl Iterator<Item = (&Selection, &(usize, usize))> {
        self.modules
            .values()
            .flat_map(|module| module.selections.iter())
    }

    /// The modules written after the root module of `root`, read from the file
    /// the first time they are asked for.
    fn trailing_file(&self, root: &Path) -> Option<Arc<TrailingFile>> {
        self.trailing_files
            .borrow_mut()
            .entry(root.to_path_buf())
            .or_insert_with(|| TrailingFile::read(root).map(Arc::new))
            .clone()
    }

    /// The text of the module at `path`: a file, a standard module, or a module
    /// written after the root module, that [`ModuleRegistry::find_module`]
    /// resolved to its source.
    fn module_source(&self, path: &Path) -> std::io::Result<String> {
        if let Some(source) = standard_module_source(path) {
            return Ok(source.to_string());
        }
        let root = root_file(path);
        if root == path {
            return crate::source::read_module(path);
        }
        path.file_stem()
            .and_then(|stem| stem.to_str())
            .zip(self.trailing_file(root))
            .and_then(|(name, file)| file.source(name))
            .ok_or_else(|| std::io::Error::from(std::io::ErrorKind::NotFound))
    }

    pub fn add_search_path(&mut self, path: PathBuf) {
        self.search_paths.push(path);
    }

    pub fn load(&mut self, name: &str, base_path: &Path) -> Result<&Spec, ModuleError> {
        let name: Arc<str> = name.into();

        if self.modules.contains_key(&name) {
            return self.modules.get(&name).ok_or(ModuleError::NotFound(name));
        }
        if self.circle.is_none() && self.loading.contains(&name) {
            self.circle = Some(ModuleError::cycle(&self.loading, &name));
        }
        if let Some(circle) = &self.circle {
            return Err(circle.clone());
        }
        self.loading.push(name.clone());
        let read = self.read_module(&name, base_path);
        self.loading.pop();
        self.modules.insert(name.clone(), read?);
        self.modules.get(&name).ok_or(ModuleError::NotFound(name))
    }

    /// The modules that the file of the module `name` holds and those it imports.
    fn file_imports(&self, name: &Arc<str>, base_path: &Path) -> Option<FileImports> {
        let content = self.module_source(&self.find_module(name, base_path).ok()?);
        let symbols = BTreeSet::new();
        let parsed =
            parse_module_source(&content.ok()?, &self.overrides, &symbols, &self.selections);
        Some(self.imports_of_files(name, &parsed.ok()?.0, base_path))
    }

    /// The [`FileImports`] of `module`, without the standard modules.
    fn imports_of_files(&self, name: &str, module: &Spec, base_path: &Path) -> FileImports {
        let mut imports = FileImports::of(name, module);
        let is_file = |module: &Arc<str>| !self.is_standard(module, base_path);
        imports.imported.retain(is_file);
        imports
    }

    /// The module `name` parsed from its file, naming the nested modules it sees by their paths.
    fn read_module(&mut self, name: &Arc<str>, base_path: &Path) -> Result<Spec, ModuleError> {
        let file_path = self.find_module(name, base_path)?;
        let content = self
            .module_source(&file_path)
            .map_err(|e| ModuleError::IoError(format!("{}: {}", file_path.display(), e)))?;

        let file: Arc<str> = file_path.display().to_string().into();
        let parsed = self.parse_named(name, &content, &BTreeSet::new(), base_path);
        let parsed = parsed.map_err(|e| {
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

        let mut spec = parsed?
            .ok_or_else(|| ModuleError::NotFound(name.clone()))?
            .0;
        self.link(&mut spec, base_path);
        self.keep_first_instances(&mut spec, base_path)
            .map_err(|error| ModuleError::ParseError(format!("{file}: {error}")))?;
        self.declare_enclosing_imports(&mut spec, base_path);
        self.give_meanings_around(name, &mut spec, base_path);
        locate_unparsed(&mut spec, &file);
        Ok(spec)
    }

    /// [`ModuleRegistry::load`], with the module parsed again if it imports infix symbols it was
    /// parsed without, so it tells what it defines with them. If that fails, the module stays
    /// as it is, and merging it reports why. This also loads what the module imports.
    fn load_with_imported_symbols(
        &mut self,
        name: &Arc<str>,
        base_path: &Path,
    ) -> Result<&Spec, ModuleError> {
        if self.reparsing.contains(name) {
            return self.load(name, base_path);
        }
        self.reparsing.push(name.clone());
        let known = self.know_imported_symbols(name, base_path);
        self.reparsing.pop();
        known?;
        self.load(name, base_path)
    }

    fn know_imported_symbols(
        &mut self,
        name: &Arc<str>,
        base_path: &Path,
    ) -> Result<(), ModuleError> {
        let module = self.load(name, base_path)?;
        let (extends, instances) = (module.extends.clone(), module.instances.clone());
        let around = module.nested.clone();
        let known = module.infix_symbols.clone();
        let inherited: BTreeSet<Arc<str>> =
            inherited_infix_symbols(&extends, around.as_deref(), &instances, self, base_path)
                .difference(&known)
                .cloned()
                .collect();
        if !inherited.is_empty() {
            self.reparse_with_infix_symbols(name, base_path, inherited)
                .ok();
        }
        Ok(())
    }

    /// Whether one of the modules loaded so far makes a random choice.
    fn has_random_choice(&self) -> bool {
        self.modules.values().any(Spec::chooses_at_random)
    }

    /// Whether the root module or one loaded so far applies the standard operator `name` through
    /// an instance.
    fn selects_operator(&self, name: &str) -> bool {
        let key = crate::ast::selected_operator_key(name);
        self.selected_operators.contains(&key)
            || self
                .modules
                .values()
                .any(|module| module.selects_operator(name))
    }

    /// The [`crate::ast::selected_operator_key`]s of the modules loaded so far.
    fn selected_operator_keys(&self) -> impl Iterator<Item = Arc<str>> {
        self.modules
            .values()
            .flat_map(|module| &module.infix_symbols)
            .filter(|symbol| symbol.starts_with('!'))
            .cloned()
    }

    /// The module `name` of the text `content`, parsed with its uses of the
    /// built-in infix `symbols` applying definitions it extends, and a nested
    /// module also knowing the symbols that the modules around it extend; `None`
    /// when `name` is the path of a nested module that `content` does not hold.
    fn parse_named(
        &mut self,
        name: &str,
        content: &str,
        symbols: &BTreeSet<Arc<str>>,
        base_path: &Path,
    ) -> Result<Option<ParsedModule>, parser::ParseError> {
        let parsed = self.parse_with_names_extended(name, content, symbols, base_path)?;
        if !name.contains('!') {
            return Ok(nested_module(parsed, name));
        }
        let outermost = parsed.0.clone();
        let Some((mut module, warnings)) = nested_module(parsed, name) else {
            return Ok(None);
        };
        let repeated = self.repeated_in_lets_around(&module, &outermost, base_path);
        name_apart(&mut module, repeated);
        Ok(Some((module, warnings)))
    }

    /// The outermost module of the text that [`ModuleRegistry::parse_named`] parses.
    fn parse_with_names_extended(
        &mut self,
        name: &str,
        content: &str,
        symbols: &BTreeSet<Arc<str>>,
        base_path: &Path,
    ) -> Result<ParsedModule, parser::ParseError> {
        let side_effect = self
            .has_side_effect
            .then(|| crate::ast::SIDE_EFFECT_KEY.into());
        let symbols: BTreeSet<Arc<str>> = symbols
            .iter()
            .cloned()
            .chain(side_effect)
            .chain(self.replaced_book_modules(name, base_path))
            .collect();
        let parsed = parse_module_source(content, &self.overrides, &symbols, &self.selections)?;
        if !name.contains('!') {
            return Ok(parsed);
        }
        let Some((mut linked, _)) = nested_module(parsed.clone(), name) else {
            return Ok(parsed);
        };
        self.link(&mut linked, base_path);
        let Some(scope) = &linked.nested else {
            return Ok(parsed);
        };
        let inherited = inherited_infix_symbols(&linked.extends, Some(scope), &[], self, base_path);
        let extended = self.names_extended_in(name, &parsed.0, base_path);
        if extended.is_empty() && inherited.is_subset(&linked.infix_symbols) {
            return Ok(parsed);
        }
        let symbols = symbols
            .iter()
            .cloned()
            .chain(inherited)
            .chain(extended)
            .collect();
        parse_module_source(content, &self.overrides, &symbols, &self.selections)
    }

    /// The [`crate::ast::extended_key`]s of the nested module `path` of `outermost` and of those
    /// it is nested in: the names that one sees with different definitions around it and through what it extends. With
    /// them come the standard names that the modules around one import another definition of.
    fn names_extended_in(
        &mut self,
        path: &str,
        outermost: &Spec,
        base_path: &Path,
    ) -> BTreeSet<Arc<str>> {
        let ends = path.match_indices('!').map(|(end, _)| end).skip(1);
        let paths: Vec<&str> = ends.chain([path.len()]).map(|end| &path[..end]).collect();
        let mut keys = BTreeSet::new();
        for path in paths {
            let Some((mut nested, _)) = nested_module((outermost.clone(), Vec::new()), path) else {
                continue;
            };
            self.link(&mut nested, base_path);
            let Some(scope) = &nested.nested else {
                continue;
            };
            let symbols = self.imported_symbols(&nested.extends, None, &[], base_path);
            let names = self.imported_names(&nested.extends, &[], base_path);
            let around = self.imported_names(&scope.extends, &scope.instances, base_path);
            let symbols_around =
                self.imported_symbols(&scope.extends, None, &scope.instances, base_path);
            let is_same = |name: &Arc<str>| {
                let source = source_among(&symbols, name);
                !scope.captured.contains(name)
                    && source == source_among(&symbols_around, name)
                    && (source == Some(SymbolSource::Standard)
                        || (names.origins.contains_key(name)
                            && names.origins.get(name) == around.origins.get(name)))
            };
            let seen_around: BTreeSet<&Arc<str>> = scope
                .captured
                .iter()
                .chain(around.names())
                .chain(symbols_around.keys())
                .collect();
            for name in seen_around.into_iter().filter(|name| !is_same(name)) {
                let is_standard = match symbols.get(name) {
                    Some((source, _)) => *source == SymbolSource::Standard,
                    None if names.contains(name) => false,
                    None => continue,
                };
                keys.insert(crate::ast::extended_key(path, name, is_standard));
                let around = source_among(&symbols_around, name);
                if is_standard && around == Some(SymbolSource::Specification) {
                    keys.insert(name.clone());
                }
            }
        }
        keys
    }

    /// Points each `EXTENDS` and `INSTANCE` in `spec`, and in what `spec` sees of
    /// the modules around it, of a module nested in one extended there at that
    /// module: `EXTENDS M` makes the modules written inside `M` visible, also to
    /// the modules named after it, and `INSTANCE M` does not.
    fn link(&mut self, spec: &mut Spec, base_path: &Path) {
        self.leave_out_native_instances(spec, base_path);
        let extended = self.link_extends(spec, base_path);
        let around = spec
            .nested
            .as_deref_mut()
            .map(|scope| &mut scope.instances)
            .into_iter()
            .flatten();
        for inst in around.chain(&mut spec.instances) {
            if let Some(path) = self.nested_in(
                &extended,
                &inst.module_name,
                base_path,
                &mut BTreeSet::new(),
            ) {
                inst.module_name = path;
            }
        }
    }

    /// Takes out of `spec`, a module named like a standard one, each instance that only definitions
    /// left to the native operators use and whose module does not parse, or imports one that does
    /// not: tla-rs cannot read a module that defines `+`, and nothing here needs it.
    fn leave_out_native_instances(&mut self, spec: &mut Spec, base_path: &Path) {
        for alias in std::mem::take(&mut spec.written_names.native_instances) {
            let is_instance = |inst: &InstanceDecl| inst.alias.as_ref() == Some(&alias);
            let instances = spec.instances.iter().filter(|inst| is_instance(inst));
            let modules: Vec<Arc<str>> = instances.map(|inst| inst.module_name.clone()).collect();
            if !self.all_parse(modules, base_path) {
                spec.instances.retain(|inst| !is_instance(inst));
            }
        }
    }

    /// Whether each of `modules`, and each one they import, parses if it is found.
    fn all_parse(&mut self, modules: Vec<Arc<str>>, base_path: &Path) -> bool {
        let mut pending = modules;
        let mut seen = BTreeSet::new();
        while let Some(name) = pending.pop() {
            if self.is_standard(&name, base_path) || !seen.insert(name.clone()) {
                continue;
            }
            match self.load(&name, base_path) {
                Ok(module) => pending.extend(referenced_modules(module)),
                Err(ModuleError::ParseError(_)) => return false,
                Err(_) => continue,
            }
        }
        true
    }

    /// Takes out of `spec` each named instance of a module that it has an instance of under the
    /// same name already, with as many parameters: from a module it extends, from an unnamed
    /// `INSTANCE` before it, or from the modules around it. The first one counts, as in SANY,
    /// also before an instance of a `LET`, whose body then uses the first. One of a `LET` stays where
    /// it is of another module and nothing uses a name through it that one of those shows too.
    /// Returns a warning for each, and the error of an instance that is not the same.
    fn keep_first_instances(
        &mut self,
        spec: &mut Spec,
        base_path: &Path,
    ) -> Result<Vec<String>, String> {
        if spec.instances.iter().all(|inst| inst.alias.is_none()) {
            return Ok(Vec::new());
        }
        let mut before = self.imported_names(&spec.extends, &[], base_path);
        if let Some(scope) = &spec.nested {
            before.instances.extend(scope.instances.iter().cloned());
            before.include(&self.imported_names(&scope.extends, &scope.instances, base_path));
        }
        let mut warnings = Vec::new();
        let mut kept = Vec::new();
        let mut repeated_in_let = Vec::new();
        let instances = std::mem::take(&mut spec.instances);
        let uses = std::cell::OnceCell::new();
        for inst in instances.iter().cloned() {
            let Some(alias) = &inst.alias else {
                let shown = self.exported_names(&inst.module_name, base_path);
                let origins = shown.origins.iter();
                let new: Vec<(Arc<str>, Arc<str>)> = origins
                    .filter(|(name, _)| !before.contains(name))
                    .map(|(name, module)| (name.clone(), module.clone()))
                    .collect();
                before.include_definitions(&shown);
                before.origins.extend(new);
                kept.push(inst);
                continue;
            };
            let in_let = crate::ast::let_instance_name(alias);
            let name: Arc<str> = in_let.map_or_else(|| alias.clone(), Arc::from);
            let mut known = before.instances.iter();
            let Some(first) = known.find(|first| first.alias.as_ref() == Some(&name)) else {
                kept.push(inst);
                continue;
            };
            let (line, column) = inst.site;
            let place = match before.origins.get(&name) {
                Some(module) => format!("in module {}", shown_path(module)),
                None => format!("in a module around this one, on line {}", first.site.0),
            };
            if in_let.is_some()
                && first.module_name != inst.module_name
                && !(before.instances.iter())
                    .chain(&before.later_instances)
                    .filter(|seen| seen.alias.as_ref() == Some(&name))
                    .any(|seen| {
                        let uses = uses.get_or_init(|| uses_through_instances(spec, &instances));
                        self.shows_one_of(&seen.module_name, uses.get(alias.as_ref()), base_path)
                    })
            {
                kept.push(inst);
                continue;
            }
            if first.module_name != inst.module_name || first.params.len() != inst.params.len() {
                return Err(format!(
                    "multiple definitions of `{name}` (line {line}, column {column}): the first \
                     one is {place}"
                ));
            }
            warnings.push(format!(
                "`{name}` (line {line}, column {column}) is an instance of `{}` already, {place}; \
                 the first one counts",
                inst.module_name
            ));
            let paths = self.paths_by_written_name(&inst, base_path).into_iter();
            repeated_in_let.extend(paths.map(|(path, written)| (path, Expr::Var(written))));
            spec.written_names.repeated.push(inst);
        }
        spec.instances = kept;
        rename_in_module(spec, &repeated_in_let);
        Ok(warnings)
    }

    /// Whether an instance of `module` shows one of `names`: an operator or an instance, of its
    /// own or imported, and not one that is `LOCAL`.
    fn shows_one_of(
        &mut self,
        module: &Arc<str>,
        names: Option<&BTreeSet<Arc<str>>>,
        base_path: &Path,
    ) -> bool {
        let Some(names) = names else {
            return false;
        };
        let shown = self.exported_names(module, base_path);
        let symbols = self.shown_symbols(module, base_path);
        names.iter().any(|name| {
            shown.definitions.contains(name)
                || declares_instance(&shown.instances, name)
                || symbols.contains_key(name)
        })
    }

    /// The instance `inst` and those nested in it, each by the path that the parser gives it and by
    /// the one that starts from the name that `inst` has in its `LET`; none for another instance.
    fn paths_by_written_name(
        &mut self,
        inst: &InstanceDecl,
        base_path: &Path,
    ) -> Vec<(Arc<str>, Arc<str>)> {
        let Some((alias, name)) = (inst.alias.as_ref())
            .and_then(|alias| Some((alias, crate::ast::let_instance_name(alias)?)))
        else {
            return Vec::new();
        };
        let mut lookup = |module: &Arc<str>| {
            let exported = self.exported_names(module, base_path);
            Some(exported.instances.clone())
        };
        nested_paths(std::slice::from_ref(inst), &mut lookup, &mut Vec::new())
            .into_iter()
            .map(|nested| {
                let written = format!("{name}{}", &nested.path[alias.len()..]);
                (nested.path, written.into())
            })
            .collect()
    }

    /// What replaces the instances of a `LET` in the modules around the nested module `spec` that
    /// [`ModuleRegistry::keep_first_instances`] takes out there, which the definitions that
    /// `spec` has from them use. `outermost` is the module around all of them.
    fn repeated_in_lets_around(
        &mut self,
        spec: &Spec,
        outermost: &Spec,
        base_path: &Path,
    ) -> Vec<(Arc<str>, Arc<str>)> {
        let Some(scope) = &spec.nested else {
            return Vec::new();
        };
        let is_of_let = |inst: &InstanceDecl| {
            let alias = inst.alias.as_deref();
            alias.is_some_and(|alias| crate::ast::let_instance_name(alias).is_some())
        };
        if !scope.instances.iter().any(is_of_let) {
            return Vec::new();
        }
        let mut repeated = Vec::new();
        for (end, _) in scope.path.match_indices('!') {
            let path = &scope.path[..end];
            let Some((mut outer, _)) = nested_module((outermost.clone(), Vec::new()), path) else {
                continue;
            };
            let seen = |inst: &InstanceDecl| {
                let mut before = scope.instances.iter();
                before.any(|before| before.site == inst.site)
            };
            outer.instances.retain(seen);
            self.link(&mut outer, base_path);
            if self.keep_first_instances(&mut outer, base_path).is_err() {
                continue;
            }
            for inst in &outer.written_names.repeated {
                let paths = self.paths_by_written_name(inst, base_path).into_iter();
                repeated.extend(
                    paths.map(|(nested, written)| (nested, crate::ast::around_key(&written, path))),
                );
            }
        }
        repeated
    }

    /// The part of [`ModuleRegistry::link`] about `EXTENDS`; returns the modules
    /// that `spec` and those around it extend, outermost first.
    fn link_extends(&mut self, spec: &mut Spec, base_path: &Path) -> Vec<Arc<str>> {
        let mut extended: Vec<Arc<str>> = Vec::new();
        let around = spec.nested.as_deref_mut().map(|scope| &mut scope.extends);
        for module in around.into_iter().flatten().chain(&mut spec.extends) {
            if let Some(path) = self.nested_in(&extended, module, base_path, &mut BTreeSet::new()) {
                *module = path;
            }
            extended.push(module.clone());
        }
        extended
    }

    /// The path of the module `name` nested in one of `modules` or of those they
    /// extend.
    fn nested_in(
        &mut self,
        modules: &[Arc<str>],
        name: &Arc<str>,
        base_path: &Path,
        visited: &mut BTreeSet<Arc<str>>,
    ) -> Option<Arc<str>> {
        modules.iter().find_map(|module| {
            if self.is_standard(module, base_path) || !visited.insert(module.clone()) {
                return None;
            }
            let outline = self.outline(module, base_path)?;
            match outline.nested.contains(name) {
                true => Some(format!("{module}!{name}").into()),
                false => self.nested_in(&outline.extends, name, base_path, visited),
            }
        })
    }

    /// The [`Outline`] of `module`, `None` when it is not found or does not parse.
    fn outline(&mut self, module: &Arc<str>, base_path: &Path) -> Option<Arc<Outline>> {
        if let Some(known) = self.outlines.get(module) {
            return Some(known.clone());
        }
        let content = self
            .module_source(&self.find_module(module, base_path).ok()?)
            .ok()?;
        let parsed = parse_module_source(
            &content,
            &self.overrides,
            &BTreeSet::new(),
            &self.selections,
        );
        let (mut parsed, _) = nested_module(parsed.ok()?, module)?;
        let outline = |parsed: &Spec| {
            Arc::new(Outline {
                extends: parsed.extends.clone(),
                nested: parsed.nested_modules.keys().cloned().collect(),
            })
        };
        self.outlines.insert(module.clone(), outline(&parsed));
        self.link_extends(&mut parsed, base_path);
        let linked = outline(&parsed);
        self.outlines.insert(module.clone(), linked.clone());
        Some(linked)
    }

    /// Declares in the nested module `spec` the names that the modules around it
    /// import before it, by `EXTENDS` or an unnamed `INSTANCE`, and the paths to
    /// the instances of the instances they declare, as [`Spec::nested`] says,
    /// except those `spec` defines or extends itself. Of a name that its own
    /// unnamed `INSTANCE` brings in too, SANY keeps the one around it.
    fn declare_enclosing_imports(&mut self, spec: &mut Spec, base_path: &Path) {
        let Some(scope) = spec.nested.clone() else {
            return;
        };
        let around = self.imported_names(&scope.extends, &scope.instances, base_path);
        let extended = self.imported_names(&spec.extends, &[], base_path);
        let extended_symbols = self.imported_symbols(&spec.extends, None, &[], base_path);
        let instances: Vec<InstanceDecl> = scope
            .instances
            .iter()
            .chain(&around.instances)
            .cloned()
            .collect();
        let paths = nested_paths(
            &instances,
            &mut |module| Some(self.exported_names(module, base_path).instances.clone()),
            &mut Vec::new(),
        );
        let hidden = |name: &Arc<str>, spec: &Spec| {
            spec.definitions.contains_key(name)
                || spec.vars.contains(name)
                || spec.constants.contains(name)
                || extended.contains(name)
                || extended_symbols.contains_key(name)
        };
        let mut captured = scope.captured;
        for var in around.variables {
            if !hidden(&var, spec) {
                spec.vars.push(var.clone());
                captured.insert(var);
            }
        }
        let imported = around.constants.iter().chain(&around.definitions);
        let infix = imported
            .filter(|name| infix_symbol(name).is_some())
            .filter(|name| !extended_symbols.contains_key(*name))
            .cloned();
        spec.infix_symbols.extend(infix);
        for name in around
            .constants
            .into_iter()
            .chain(around.definitions)
            .chain(paths.into_iter().map(|nested| nested.path))
        {
            if !hidden(&name, spec) {
                spec.constants.push(name.clone());
                captured.insert(name);
            }
        }
        if let Some(scope) = &mut spec.nested {
            scope.captured = captured;
        }
    }

    /// Gives each instance in `spec`, the module `writer`, of a module that has names for what
    /// others mean around it ([`crate::ast::around_key`]) these meanings, as if its `WITH` had
    /// them. A module nested between the two takes them from around it in turn, and what an
    /// extended module gives is in the [`Scopes`] of the merge.
    fn give_meanings_around(&mut self, writer: &str, spec: &mut Spec, base_path: &Path) {
        let mut instances = std::mem::take(&mut spec.instances);
        for inst in &mut instances {
            for key in self.names_for_around(&inst.module_name, base_path) {
                let Some((_, module)) = crate::ast::name_around(&key) else {
                    continue;
                };
                if *module == *writer {
                    let meaning = self.meaning_around(&key, spec);
                    inst.substitutions
                        .extend(meaning.map(|meaning| (key, meaning)));
                } else if let Some(scope) = &mut spec.nested
                    && !spec.constants.contains(&key)
                    && !self.extends_module(&spec.extends, &module, base_path)
                {
                    scope.captured.insert(key.clone());
                    spec.constants.push(key);
                }
            }
        }
        spec.instances = instances;
    }

    /// What the module of the [`crate::ast::around_key`] `key`, which is `spec`, means by its
    /// name.
    fn meaning_around(&self, key: &Arc<str>, spec: &Spec) -> Option<Expr> {
        let (name, module) = crate::ast::name_around(key)?;
        let replaced = self.overrides.get(&name);
        Some(
            match replaced.and_then(|by| parser::replacement_in(by, &module)) {
                Some(replaced) => Expr::Var(replaced.target.clone()),
                None => standard_operator(&name, spec).unwrap_or(Expr::Var(name)),
            },
        )
    }

    /// Whether one of `extends`, or a module that one of them extends, is `module`.
    fn extends_module(&mut self, extends: &[Arc<str>], module: &str, base_path: &Path) -> bool {
        let mut seen = BTreeSet::new();
        let mut pending = extends.to_vec();
        while let Some(name) = pending.pop() {
            if *name == *module {
                return true;
            }
            if !self.is_standard(&name, base_path)
                && seen.insert(name.clone())
                && let Some(outline) = self.outline(&name, base_path)
            {
                pending.extend(outline.extends.iter().cloned());
            }
        }
        false
    }

    /// Each [`crate::ast::around_key`] that `module`, or a nested module that it extends, declares.
    fn names_for_around(&mut self, module: &Arc<str>, base_path: &Path) -> BTreeSet<Arc<str>> {
        let mut names = BTreeSet::new();
        let mut pending = vec![module.clone()];
        let mut seen = BTreeSet::new();
        while let Some(module) = pending.pop() {
            if !module.contains('!') || !seen.insert(module.clone()) {
                continue;
            }
            let Ok(loaded) = self.load(&module, base_path) else {
                continue;
            };
            pending.extend(loaded.extends.iter().cloned());
            let is_key = |name: &&Arc<str>| crate::ast::name_around(name).is_some();
            names.extend(loaded.constants.iter().filter(is_key).cloned());
        }
        names
    }

    /// The names a module sees through the modules it `extends` and its unnamed
    /// `instances`, `LOCAL` ones among them: of an extended module all it exports
    /// ([`ModuleRegistry::exported_names`]), of an instanced one only the
    /// definitions, since the instance substitutes its variables and constants.
    fn imported_names(
        &mut self,
        extends: &[Arc<str>],
        instances: &[InstanceDecl],
        base_path: &Path,
    ) -> ScopeNames {
        let mut names = ScopeNames::default();
        for module in extends {
            names.include(&self.exported_names(module, base_path));
        }
        for inst in instances.iter().filter(|inst| inst.alias.is_none()) {
            names.include_definitions(&self.exported_names(&inst.module_name, base_path));
        }
        names
    }

    /// [`crate::checker::unknown_operator`] for `spec`, read from `spec_path`.
    pub(crate) fn unknown_operator(&mut self, spec: &Spec, spec_path: &Path) -> Option<String> {
        let mut seen: BTreeSet<Arc<str>> = BTreeSet::new();
        let mut pending = modules_of(spec, spec_path);
        while let Some(name) = pending.pop() {
            if self.is_standard(&name, spec_path) || !seen.insert(name.clone()) {
                continue;
            }
            let Ok(module) = self.load(&name, spec_path).cloned() else {
                continue;
            };
            pending.extend(modules_of(&module, Path::new(&*name)));
            let mut imported = self.imported_names(&module.extends, &module.instances, spec_path);
            if let Some(scope) = &module.nested {
                imported.include(&self.imported_names(&scope.extends, &scope.instances, spec_path));
                let around = scope.instances.iter();
                imported
                    .instances
                    .extend(around.filter(|inst| inst.alias.is_some()).cloned());
            }
            if let Some(unknown) = self.unknown_in(&module, &imported, spec_path) {
                let path: Vec<&str> = name.rsplit('!').collect();
                return Some(format!("module {}: {unknown}", path.join(" in ")));
            }
        }
        let written = spec.instances.iter().filter(|inst| inst.is_written());
        let written: Vec<InstanceDecl> = written.cloned().collect();
        let imported = self.imported_names(&spec.extends, &written, spec_path);
        self.unknown_in(spec, &imported, spec_path)
    }

    /// Why `module` cannot use an operator of a standard module that it uses.
    fn unimported_in(&mut self, module: &Spec, spec_path: &Path) -> Option<String> {
        let is_imported = |name: &str| self.imports(module, name, spec_path);
        let name = crate::stdlib::unimported_operator(module, is_imported)?;
        let writer = crate::stdlib::defining_module(name)?;
        let unnamed = module.instances.iter().filter(|inst| inst.alias.is_none());
        let is_replaced = module
            .extends
            .iter()
            .chain(unnamed.map(|inst| &inst.module_name))
            .any(|imported| **imported == *writer && !self.is_standard(imported, spec_path));
        if !is_replaced {
            return Some(crate::stdlib::not_imported(name, writer));
        }
        let is_local = self
            .load(writer, spec_path)
            .is_ok_and(|file| file.local_definitions.contains(name));
        let reason = match is_local {
            true => "defines it LOCAL, so no other module sees it",
            false => "does not define it",
        };
        Some(format!(
            "Unknown operator `{name}`: the file {writer}.tla, read in place of the standard module {writer}, {reason}"
        ))
    }

    fn unknown_in(
        &mut self,
        module: &Spec,
        imported: &ScopeNames,
        spec_path: &Path,
    ) -> Option<String> {
        self.unimported_in(module, spec_path)
            .or_else(|| self.undeclared_in(module, imported))
            .or_else(|| self.not_in_instance(module, imported, spec_path))
    }

    /// The first name that a definition, an assumption or an instance of `module`, which imports
    /// `imported`, uses though nothing declares it there, or does so only later.
    fn undeclared_in(&self, module: &Spec, imported: &ScopeNames) -> Option<String> {
        let targets: BTreeSet<&Arc<str>> = self
            .overrides
            .values()
            .flatten()
            .map(|replaced| &replaced.target)
            .collect();
        let sites = own_sites(module);
        let is_known = |name: &Arc<str>| {
            module.vars.contains(name)
                || module.constants.contains(name)
                || module.definitions.contains_key(name)
                || module.theorem_names.contains(name)
                || declares_instance(&module.instances, name)
                || imported.contains(name)
                || matches!(&**name, "BOOLEAN" | "STRING")
        };
        let is_standard = |infix: &str| {
            let mut standard = STANDARD_INFIX_OPERATORS.iter();
            standard.any(|(_, symbol, _)| *symbol == infix)
        };
        let is_written = |name: &Arc<str>| {
            !targets.contains(name)
                && match crate::ast::infix_symbol(name) {
                    Some(infix) => is_written_infix(infix) && !is_standard(infix),
                    None => is_identifier(name),
                }
        };
        let unknown = |used: &WrittenExpr| {
            let names = crate::eval::free_names(used.expr, &used.bound);
            names.into_iter().filter(is_written).find_map(|name| {
                let line = used.site.0;
                let shown = crate::ast::written_name(&name);
                let is_recursive = module.written_names.declarations.contains_key(&name);
                if used.defines == Some(&name) && !is_recursive && !imported.contains(&name) {
                    let hint = match declares_instance(&module.instances, &name) {
                        true => "",
                        false => ", which needs a RECURSIVE declaration",
                    };
                    return Some(format!(
                        "Unknown operator `{shown}` (line {line}): it is used in its own definition{hint}"
                    ));
                }
                match sites.get(&name) {
                    Some(site) if *site > used.site && !imported.contains(&name) => Some(format!(
                        "Unknown operator `{shown}` (line {line}): it is defined later, on line {}",
                        site.0
                    )),
                    Some(_) => None,
                    None => (!is_known(&name) && !imported.is_partial).then(|| {
                        format!("Unknown operator `{shown}` (line {line})")
                    }),
                }
            })
        };
        let mut written = written_exprs(module);
        written.sort_by_key(|used| used.site);
        written.iter().find_map(unknown)
    }

    /// The first `I!Op` in `module`, which imports `imported`, for which no module of a named
    /// instance `I` has an `Op`. Instances of the same name and different modules can come from
    /// several imports, and then SANY takes the operators of all of them.
    fn not_in_instance(
        &mut self,
        module: &Spec,
        imported: &ScopeNames,
        spec_path: &Path,
    ) -> Option<String> {
        let mut used: Vec<(Arc<str>, Arc<str>, usize)> = Vec::new();
        for written in written_exprs(module) {
            let mut pending = vec![written.expr];
            while let Some(expr) = pending.pop() {
                if let Expr::QualifiedCall(instance, operator, _) = expr
                    && let Expr::Var(alias) | Expr::FnCall(alias, _) = instance.as_ref()
                    && is_identifier(operator)
                {
                    used.push((alias.clone(), operator.clone(), written.site.0));
                }
                crate::eval::for_each_part(expr, &mut |part| pending.push(part));
            }
        }
        used.into_iter().find_map(|(alias, operator, line)| {
            let is_of_alias = |inst: &&InstanceDecl| inst.alias.as_ref() == Some(&alias);
            let mut visible = module.instances.iter().chain(&imported.instances);
            visible.find(is_of_alias)?;
            let elsewhere = self.modules.values().flat_map(|loaded| &loaded.instances);
            let candidates: BTreeSet<Arc<str>> = module
                .instances
                .iter()
                .chain(&imported.instances)
                .chain(elsewhere)
                .filter(is_of_alias)
                .map(|inst| inst.module_name.clone())
                .collect();
            let is_shown = parser::standard_names().any(|name| *name == *operator)
                || candidates.iter().any(|candidate| {
                    let shown = self.exported_names(candidate, spec_path);
                    shown.is_partial || shown.contains(&operator)
                });
            (!is_shown).then(|| {
                let instance = crate::ast::instance_display(&alias);
                format!("operator {operator} not found in instance {instance} (line {line})")
            })
        })
    }

    /// The names a module extending `module` sees of it: what `module` declares and
    /// defines and what it imports in turn, without what it writes `LOCAL` and what
    /// it sees only because a module around it does. Empty for a standard module
    /// and for one that does not load.
    fn exported_names(&mut self, module: &Arc<str>, base_path: &Path) -> Arc<ScopeNames> {
        if let Some(known) = self.exported.get(module) {
            return known.clone();
        }
        if self.is_standard(module, base_path) {
            let mut names = ScopeNames {
                definitions: crate::stdlib::plain_operators(module)
                    .iter()
                    .map(|name| Arc::from(*name))
                    .collect(),
                ..ScopeNames::default()
            };
            names.originate_in(module);
            return Arc::new(names);
        }
        let Ok(loaded) = self.load_with_imported_symbols(module, base_path) else {
            return Arc::new(ScopeNames {
                is_partial: true,
                ..ScopeNames::default()
            });
        };
        let own = |name: &&Arc<str>| {
            loaded
                .nested
                .as_ref()
                .is_none_or(|scope| !scope.captured.contains(*name))
        };
        let instances = loaded.instances.clone();
        let local = loaded.local_names();
        let mut names = ScopeNames {
            variables: loaded.vars.iter().filter(own).cloned().collect(),
            constants: loaded.constants.iter().filter(own).cloned().collect(),
            definitions: loaded
                .definitions
                .keys()
                .filter(|name| !loaded.defines_local(name))
                .cloned()
                .collect(),
            instances: public_instances(loaded)
                .iter()
                .filter(|inst| inst.alias.is_some())
                .cloned()
                .collect(),
            origins: BTreeMap::new(),
            later_instances: Vec::new(),
            is_partial: false,
        };
        names.originate_in(module);
        let extends = loaded.extends.clone();
        let captured = loaded.nested.as_ref().map(|scope| scope.captured.clone());
        self.exported.insert(module.clone(), Arc::default());
        names.include(&self.imported_names(&extends, &[], base_path));
        let mut instanced = self.shown_by_instances(&instances, base_path);
        instanced.forget(&captured.unwrap_or_default());
        instanced.forget(&local);
        names.include_definitions(&instanced);
        let hidden: BTreeSet<Arc<str>> = redefinable_names()
            .filter(|key| names.definitions.contains(key))
            .filter(|key| !self.can_show(module, key, base_path))
            .collect();
        names.forget(&hidden);
        names.originate_in(module);
        let names = Arc::new(names);
        self.exported.insert(module.clone(), names.clone());
        names
    }

    /// The [`redefinable_names`] that a module sees through the modules it `extends` and its
    /// unnamed `instances`, with whether importers get the first definition from it: not when a
    /// `LOCAL INSTANCE` brings it in, or when the modules `around` it do, which come between.
    fn imported_symbols(
        &mut self,
        extends: &[Arc<str>],
        around: Option<&crate::ast::NestedScope>,
        instances: &[InstanceDecl],
        base_path: &Path,
    ) -> BTreeMap<Arc<str>, (SymbolSource, bool)> {
        let around: Vec<Arc<str>> = around
            .into_iter()
            .flat_map(|scope| {
                let unnamed = scope.instances.iter().filter(|inst| inst.alias.is_none());
                let extended = scope.extends.iter();
                extended.chain(unnamed.map(|inst| &inst.module_name))
            })
            .cloned()
            .collect();
        let mut imported = BTreeMap::new();
        let extended = extends.iter().map(|module| (module, true));
        let unnamed = instances.iter().filter(|inst| inst.alias.is_none());
        for (module, is_shown) in extended
            .chain(around.iter().map(|module| (module, false)))
            .chain(unnamed.map(|inst| (&inst.module_name, !inst.local)))
        {
            for (key, source) in self.shown_symbols(module, base_path).iter() {
                imported.entry(key.clone()).or_insert((*source, is_shown));
            }
        }
        imported
    }

    /// Whether `module` sees a meaning of the standard operator `name` through a module that it
    /// or, for a nested one, a module around it imports.
    pub(crate) fn imports(&mut self, module: &Spec, name: &str, base_path: &Path) -> bool {
        let name: Arc<str> = name.into();
        let around = module.nested.as_deref();
        let written: Vec<InstanceDecl> = module
            .instances
            .iter()
            .filter(|inst| inst.is_written())
            .cloned()
            .collect();
        let symbols = self.imported_symbols(&module.extends, around, &written, base_path);
        let is_given = |names: &ScopeNames| names.contains(&name);
        symbols.contains_key(&name)
            || is_given(&self.imported_names(&module.extends, &written, base_path))
            || around.is_some_and(|scope| {
                is_given(&self.imported_names(&scope.extends, &scope.instances, base_path))
            })
    }

    /// The [`redefinable_names`] that `module` shows to those importing it.
    fn shown_symbols(&mut self, module: &Arc<str>, base_path: &Path) -> Arc<ShownSymbols> {
        if let Some(known) = self.symbols.get(module) {
            return known.clone();
        }
        let shown = Arc::new(match self.is_standard(module, base_path) {
            true => standard_symbols(module),
            false => self.symbols_of_file(module, base_path),
        });
        self.symbols.insert(module.clone(), shown.clone());
        shown
    }

    /// [`ModuleRegistry::shown_symbols`] of a module as its file writes it.
    fn symbols_of_file(&mut self, module: &Arc<str>, base_path: &Path) -> ShownSymbols {
        let Ok(loaded) = self.load(module, base_path) else {
            return ShownSymbols::default();
        };
        let own: BTreeMap<Arc<str>, bool> = redefinable_names()
            .filter(|key| {
                loaded.definition_sites.contains_key(key) || loaded.theorem_names.contains(key)
            })
            .map(|key| (key.clone(), loaded.defines_local(&key)))
            .collect();
        let (extends, instances) = (loaded.extends.clone(), loaded.instances.clone());
        let around = loaded.nested.clone();
        self.symbols.insert(module.clone(), Arc::default());
        let imported = self.imported_symbols(&extends, around.as_deref(), &instances, base_path);
        let passed_on = imported
            .into_iter()
            .filter(|(key, (_, is_shown))| *is_shown && !own.contains_key(key))
            .map(|(key, (source, _))| (key, source));
        let written = own.iter().filter(|(_, is_local)| !**is_local);
        written
            .map(|(key, _)| (key.clone(), SymbolSource::Specification))
            .chain(passed_on)
            .collect()
    }

    /// Whether `module` can show a definition of `name` that a module of the specification
    /// writes: not when `name` is a symbol that a standard module gives it first.
    fn can_show(&mut self, module: &Arc<str>, name: &Arc<str>, base_path: &Path) -> bool {
        !redefinable_names().any(|key| key == *name)
            || self.shown_symbols(module, base_path).get(name) == Some(&SymbolSource::Specification)
    }

    /// The definitions that the unnamed `instances` of a module bring to those importing it.
    /// The first instance with a name counts, so a `LOCAL` one hides the name of a later one.
    fn shown_by_instances(&mut self, instances: &[InstanceDecl], base_path: &Path) -> ScopeNames {
        let mut shown = ScopeNames::default();
        let mut hidden: BTreeSet<Arc<str>> = BTreeSet::new();
        for inst in instances.iter().filter(|inst| inst.alias.is_none()) {
            let mut names = ScopeNames::default();
            names.include_definitions(&self.exported_names(&inst.module_name, base_path));
            names.forget(&hidden);
            if !inst.local {
                shown.include_definitions(&names);
                continue;
            }
            let aliases = names.instances.iter().filter_map(|inst| inst.alias.clone());
            let brought = names.definitions.iter().cloned().chain(aliases);
            hidden.extend(brought.filter(|name| !shown.contains(name)));
        }
        shown
    }

    /// The constants and variables an `INSTANCE` of `module` has to substitute. Empty for a
    /// standard module and for one that does not load.
    fn declared_names(&mut self, module: &Arc<str>, base_path: &Path) -> Arc<DeclaredNames> {
        if let Some(known) = self.declared.get(module) {
            return known.clone();
        }
        if self.is_standard(module, base_path) {
            return Arc::default();
        }
        let Ok(loaded) = self.load(module, base_path) else {
            return Arc::default();
        };
        let captured = captured_names(loaded);
        let own = |names: &[Arc<str>]| -> BTreeSet<Arc<str>> {
            let is_own = |name: &&Arc<str>| !captured.contains(*name);
            names.iter().filter(is_own).cloned().collect()
        };
        let mut names = DeclaredNames {
            variables: own(&loaded.vars),
            constants: own(&loaded.constants),
        };
        let extends = loaded.extends.clone();
        self.declared.insert(module.clone(), Arc::default());
        for extended in &extends {
            let inherited = self.declared_names(extended, base_path);
            names.variables.extend(inherited.variables.iter().cloned());
            names.constants.extend(inherited.constants.iter().cloned());
        }
        let names = Arc::new(names);
        self.declared.insert(module.clone(), names.clone());
        names
    }

    /// Where module `name` is written: for the path of a nested module, where the
    /// outermost module around it is; otherwise a file `name.tla` next to the root
    /// module `base_path` or on a search path, then a standard module, then a
    /// module written after the root module in the root's file, the order in
    /// which TLC resolves a name. The last is named by the root's path followed
    /// by `name.tla`, which [`ModuleRegistry::module_source`] reads.
    fn find_module(&self, name: &str, base_path: &Path) -> Result<PathBuf, ModuleError> {
        let root = root_file(base_path);
        let name = match name.split_once('!') {
            Some((outermost, _)) => {
                let is_root = crate::source::read_module(root)
                    .ok()
                    .and_then(|content| parser::module_name(&content))
                    .is_some_and(|written| *written == *outermost);
                if is_root {
                    return Ok(root.to_path_buf());
                }
                outermost
            }
            None => name,
        };
        let filename = format!("{}.tla", name);
        let file = match crate::stdlib::is_stdlib_module(name) {
            true => self.replacing_file(name, root),
            false => self.module_file(name, root),
        };
        if let Some(file) = file {
            return Ok(file);
        }

        let standard = Path::new(STANDARD_MODULE_DIR).join(&filename);
        if standard_module_source(&standard).is_some() {
            return Ok(standard);
        }

        self.trailing_file(root)
            .and_then(|file| file.header(name))
            .map(|_| root.join(&filename))
            .ok_or_else(|| ModuleError::NotFound(name.into()))
    }

    /// The file `name.tla` next to the root module's file `root` or on a search path.
    fn module_file(&self, name: &str, root: &Path) -> Option<PathBuf> {
        let filename = format!("{name}.tla");
        let base_dir = root.parent().unwrap_or(Path::new("."));
        std::iter::once(base_dir)
            .chain(self.search_paths.iter().map(PathBuf::as_path))
            .map(|directory| directory.join(&filename))
            .find(|candidate| candidate.exists())
    }

    /// The file that TLC loads in place of its own standard module `name`. Not the root module
    /// `root`, nor the file of a module whose name differs in case, which a file system that
    /// ignores case finds too.
    fn replacing_file(&self, name: &str, root: &Path) -> Option<PathBuf> {
        let file = self.module_file(name, root)?;
        let is_other = file == root
            || crate::source::read_module(&file)
                .ok()
                .and_then(|content| parser::module_name(&content))
                .is_some_and(|written| *written != *name && written.eq_ignore_ascii_case(name));
        (!is_other).then_some(file)
    }

    /// Whether `name` is a standard module, with native operators. It is none when a file takes
    /// its place, or that of a module it uses, unless the file has the standard text or that of the
    /// book "Specifying Systems". Such a module is read like any other, and a standard one without a
    /// file from [`crate::stdlib::STANDARD_SOURCES`].
    pub(crate) fn is_standard(&self, name: &str, base_path: &Path) -> bool {
        crate::stdlib::is_stdlib_module(name)
            && (crate::stdlib::is_native_part(name) || !self.is_replaced(name, base_path))
    }

    /// The [`crate::ast::replaced_module_key`] of each module of the book "Specifying Systems"
    /// that the text of the standard module `name` in the book means and that is another one here.
    fn replaced_book_modules(&self, name: &str, base_path: &Path) -> Vec<Arc<str>> {
        crate::stdlib::BOOK_SOURCES
            .iter()
            .filter(|(module, _)| {
                crate::stdlib::is_stdlib_module(name) && self.is_replaced(module, base_path)
            })
            .map(|(module, _)| crate::ast::replaced_module_key(module))
            .collect()
    }

    /// Whether the module `name`, a standard one or one of [`crate::stdlib::BOOK_SOURCES`], is not
    /// the known one, because of its file or that of a module it uses.
    fn is_replaced(&self, name: &str, base_path: &Path) -> bool {
        if let Some(known) = self.replaced.borrow().get(name) {
            return *known;
        }
        let is_replaced = match self.replacing_file(name, root_file(base_path)) {
            Some(file) => crate::source::read_module(file)
                .ok()
                .and_then(|content| parser::standard_text_imports(name, &content))
                .is_none_or(|used| used.iter().any(|used| self.is_replaced(used, base_path))),
            None => {
                !crate::stdlib::is_stdlib_module(name)
                    || crate::stdlib::modules_used_by(name)
                        .iter()
                        .any(|used| self.is_replaced(used, base_path))
            }
        };
        self.replaced.borrow_mut().insert(name.into(), is_replaced);
        is_replaced
    }

    pub fn get(&self, name: &str) -> Option<&Spec> {
        self.modules.get(name)
    }

    /// A warning for the module `root` named `name`, and for each one loaded so far, that defines
    /// symbols in its own way which keep their standard meaning.
    fn native_symbol_warnings(&self, name: &Arc<str>, root: &Spec) -> Vec<String> {
        std::iter::once((name, root))
            .chain(&self.modules)
            .filter(|(_, module)| !module.written_names.native_symbols.is_empty())
            .map(|(name, module)| {
                let symbols: Vec<String> = (module.written_names.native_symbols.iter())
                    .map(|key| format!("`{}`", crate::ast::written_name(key)))
                    .collect();
                format!(
                    "the definitions of {} in {name}.tla are not used: tla-rs cannot redefine these \
                     symbols, which keep the meaning they have in the standard module {name}",
                    symbols.join(", ")
                )
            })
            .collect()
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
        let content = self
            .module_source(&source_path)
            .map_err(|error| format!("{}: {error}", source_path.display()))?;
        let module = self
            .modules
            .get(name)
            .cloned()
            .ok_or_else(|| ModuleError::NotFound(name.clone()).describe(name))?;
        let (reparsed, _) =
            reparse_with_infix_symbols(&module, &content, self, base_path, &source_path, symbols)?;
        self.modules.insert(name.clone(), reparsed);
        self.modules
            .get(name)
            .ok_or_else(|| ModuleError::NotFound(name.clone()).describe(name))
    }

    /// Completes the loaded module `name` with what it extends and instances, as
    /// [`merge_extended_declarations`] does for the root, so an instance of it
    /// sees every definition of the module and not only those written in it. The
    /// module then no longer tells what it exports, so that is found first.
    pub fn merge_declarations(&mut self, name: &str, base_path: &Path) -> Result<(), String> {
        if !self.modules.contains_key(name) {
            return Ok(());
        }
        self.exported_names(&name.into(), base_path);
        let source_path = self
            .find_module(name, base_path)
            .map_err(|error| error.describe(name))?;
        let overrides = self.overrides.clone();
        let Some(module) = self.modules.get_mut(name) else {
            return Ok(());
        };
        module.operator_overrides = overrides;
        for selection in &self.selections {
            module.selections.entry(selection.clone()).or_insert((0, 0));
        }
        merge_module_declarations(module, MergeOf::Module(name), base_path, &source_path)?;
        crate::scopes::separate_names(module);
        self.record_written(name, base_path, &source_path)
    }

    /// Keeps, for the loaded module `name`, the definitions a cfg substitution
    /// replaces as they are written, with the uses inside them replaced, that a
    /// `LET L == INSTANCE M` reaches through `L!Op`. TLC makes a `LET` instance
    /// only when it evaluates it, after it has applied the substitutions to the
    /// definitions of the modules, so `L!Op` keeps the written `Op` (see
    /// [`let_instance_body`]).
    fn record_written(
        &mut self,
        name: &str,
        base_path: &Path,
        source_path: &Path,
    ) -> Result<(), String> {
        if self.overrides.is_empty() {
            return Ok(());
        }
        let uses_only: parser::OperatorOverrides = self
            .overrides
            .iter()
            .map(|(overridden, replacements)| {
                let replacements = replacements
                    .iter()
                    .map(|replaced| parser::Override {
                        home: None,
                        ..replaced.clone()
                    })
                    .collect();
                (overridden.clone(), replacements)
            })
            .collect();
        let content = self
            .module_source(source_path)
            .map_err(|error| format!("{}: {error}", source_path.display()))?;
        let mut registry =
            Self::with_overrides(uses_only.clone()).with_selections(self.selections.clone());
        registry.has_side_effect = self.has_side_effect;
        let mut written = registry
            .parse_named(name, &content, &BTreeSet::new(), base_path)
            .map_err(|error| format!("{}: {error}", source_path.display()))?
            .ok_or_else(|| ModuleError::NotFound(name.into()).describe(name))?
            .0;
        self.link(&mut written, base_path);
        self.keep_first_instances(&mut written, base_path)?;
        self.declare_enclosing_imports(&mut written, base_path);
        self.give_meanings_around(name, &mut written, base_path);
        written.operator_overrides = uses_only;
        merge_module_declarations(
            &mut written,
            MergeOf::WrittenModule(name),
            base_path,
            source_path,
        )?;
        crate::scopes::separate_names(&mut written);
        let mut modules = SpecModules::unlisted(base_path);
        let mut definitions = WrittenDefinitions::default();
        for (defined, (params, body)) in &written.definitions {
            let (defined, params, body) = (defined.clone(), params.clone(), body.clone());
            let Some(replacements) = self.overrides.get(&defined) else {
                continue;
            };
            if parser::replacement_in(replacements, name).is_some_and(|r| r.names_for_root) {
                let seen = match parser::scoped_replacement_in(replacements, name) {
                    Some(scoped) => {
                        Arc::new(crate::config::replacement_call(&scoped.target, &params))
                    }
                    None => body.clone(),
                };
                definitions
                    .named_instance
                    .insert(defined.clone(), (params.clone(), seen));
            }
            let writer = modules.literal_writer(name, &defined);
            if let Some(seen) = let_instance_body(replacements, name, &params, writer, body) {
                definitions.let_instance.insert(defined, (params, seen));
            }
        }
        self.add_private_parts(name, &definitions, &written);
        self.written.insert(name.into(), definitions);
        Ok(())
    }

    /// Adds to the loaded module `name` what its `definitions` as written, read again as
    /// `written`, use of the modules it imports: definitions and instances whose keys are of
    /// that reading.
    fn add_private_parts(&mut self, name: &str, definitions: &WrittenDefinitions, written: &Spec) {
        let Some(module) = self.modules.get_mut(name) else {
            return;
        };
        let seen = definitions
            .let_instance
            .values()
            .chain(definitions.named_instance.values());
        let pending = seen
            .flat_map(|(_, body)| crate::eval::used_names(body))
            .collect();
        crate::config::add_used_parts(pending, written, module);
    }

    /// The definitions of the module `name`, completed by
    /// [`ModuleRegistry::merge_declarations`], that an instance of it does not
    /// show: those it sees only `LOCAL`.
    fn hidden_definitions(&self, name: &str) -> BTreeSet<Arc<str>> {
        let (Some(exported), Some(module)) = (self.exported.get(name), self.modules.get(name))
        else {
            return BTreeSet::new();
        };
        module
            .definitions
            .keys()
            .filter(|defined| !exported.definitions.contains(*defined))
            .cloned()
            .collect()
    }

    /// Whether an instance of the module `name`, completed by
    /// [`ModuleRegistry::merge_declarations`], does not show the named instance
    /// `inner`, which the module sees only `LOCAL`.
    fn hides_instance(&self, name: &str, inner: &Arc<str>) -> bool {
        self.exported
            .get(name)
            .is_some_and(|exported| !declares_instance(&exported.instances, inner))
    }

    /// The alias by which the definitions of `module`, the module of the instance
    /// `outer`, reach its named instance `inner`: another than the one a direct
    /// `outer!inner!Op` names when that shows other definitions or none.
    fn nested_use(&self, module: &str, outer: &Arc<str>, inner: &Arc<str>) -> Arc<str> {
        if self.hides_instance(module, inner) {
            return nested_alias(outer, &crate::ast::local_key(inner, module));
        }
        let direct = nested_alias(outer, inner);
        match !self.overrides.is_empty() && crate::ast::shows_written_definitions(outer) {
            true => crate::ast::used_alias(&direct),
            false => direct,
        }
    }

    /// The definitions of the loaded module `name` a cfg substitution replaces,
    /// as written (see [`ModuleRegistry::record_written`]).
    pub fn written(&self, name: &str) -> Option<&WrittenDefinitions> {
        self.written.get(name)
    }

    /// Whether the cfg puts the definition `name` in place of another.
    fn is_replacement(&self, name: &Arc<str>) -> bool {
        let mut replacements = self.overrides.values().flatten();
        replacements.any(|replacement| replacement.target == *name)
    }

    /// The definitions of `module`, which is loaded as `name`, with those of
    /// [`ModuleRegistry::written`] that its named instance `alias` shows.
    fn definitions_shown(&self, name: &str, module: &Spec, alias: &str) -> DefinitionMap {
        let written = self.written(name).map(
            |written| match crate::ast::shows_written_definitions(alias) {
                true => &written.let_instance,
                false => &written.named_instance,
            },
        );
        let own = module.definitions.iter();
        own.chain(written.into_iter().flatten())
            .map(|(name, definition)| (name.clone(), definition.clone()))
            .collect()
    }
}

/// The body `L!Op` has through a `LET L == INSTANCE` of the module `module`,
/// whose definition of `Op` (with `params`) is `written` and that
/// `replacements` replace; `None` when it is the replacement the module's uses
/// see. TLC makes a `LET` instance only when it evaluates it, from the
/// definitions as their modules write them: a substitution without a module,
/// which replaces the definition the root sees, never reaches it, and one
/// scoped to a module, which TLC records on the body of the definition,
/// reaches it for a definition with parameters (also where a substitution
/// without a module replaces the uses), and for a number or string
/// literal (`literal_writer` is the module that writes it) only through the
/// value given to the definition of that module, which TLC records on the
/// literal itself.
fn let_instance_body(
    replacements: &[parser::Override],
    module: &str,
    params: &[Arc<str>],
    literal_writer: Option<Arc<str>>,
    written: Arc<Expr>,
) -> Option<Arc<Expr>> {
    let Some(scoped) = parser::scoped_replacement_in(replacements, module) else {
        return Some(written);
    };
    let beside_unscoped =
        parser::replacement_in(replacements, module).is_some_and(|found| found.names_for_root);
    match (params.is_empty(), literal_writer) {
        (false, _) if beside_unscoped => Some(Arc::new(crate::config::replacement_call(
            &scoped.target,
            params,
        ))),
        (false, _) => None,
        (true, None) => Some(written),
        (true, Some(writer)) => Some(
            match replacements
                .iter()
                .find(|origin| !origin.names_for_root && origin.home.as_ref() == Some(&writer))
            {
                Some(origin) => Arc::new(Expr::Var(origin.target.clone())),
                None => written,
            },
        ),
    }
}

impl Default for ModuleRegistry {
    fn default() -> Self {
        Self::new()
    }
}

/// Adds the `VARIABLES`, `CONSTANTS`, `ASSUME`s and definitions of the user modules
/// `spec` extends, transitively, as in the module TLC builds from the `EXTENDS`
/// chain: variables, constants and assumptions ahead of its own, definitions under
/// its own (a module's definition overrides one it extends, the root's override
/// all). A spec that declares no variable, even through what it extends, has no
/// behavior: an `Init` or `Next` found by its name does not define one, as in TLC,
/// which checks such a module by its assumptions. A state is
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
    merge_declarations_as(spec, MergeOf::Root, spec_path)
}

/// [`merge_extended_declarations`] for the root module as `merge` says.
pub(crate) fn merge_declarations_as(
    spec: &mut Spec,
    merge: MergeOf,
    spec_path: &Path,
) -> Result<(), String> {
    let own_names = named(spec);
    merge_root_module(spec, merge, spec_path).merged?;
    if named(spec) != own_names {
        crate::primed_bindings::substitute_in_spec(spec);
    }
    define_unselectable(spec);
    crate::scopes::separate_names(spec);
    spec.forget_behavior_without_variables();
    Ok(())
}

/// The modules that a file holds nested in its module, and those they all import.
struct FileImports {
    nested: BTreeSet<Arc<str>>,
    imported: BTreeSet<Arc<str>>,
}

impl FileImports {
    /// Those of the file `name`, whose module is `module`. A module nested in a file, named by
    /// its path, stands for that file.
    fn of(name: &str, module: &Spec) -> Self {
        let mut nested = BTreeSet::new();
        let mut imported = BTreeSet::new();
        let mut pending = vec![module];
        while let Some(module) = pending.pop() {
            for used in used_modules(&module.extends, &module.instances) {
                match used.split_once('!') {
                    Some((file, _)) if file == name => {}
                    Some((file, _)) => drop(imported.insert(file.into())),
                    None => drop(imported.insert(used)),
                }
            }
            nested.extend(module.nested_modules.keys().cloned());
            pending.extend(module.nested_modules.values().map(Arc::as_ref));
        }
        Self { nested, imported }
    }
}

/// The shortest circle of files importing each other, also in their nested modules, among
/// those that `spec`, read from `spec_path`, imports, from the first of its files that `spec`
/// reaches. SANY refuses every such circle. A name
/// that one of these files gives to a nested module can mean that one, so it closes none.
fn file_circle(spec: &Spec, spec_path: &Path) -> Option<Vec<Arc<str>>> {
    let root: Arc<str> = spec_path.file_stem()?.to_str()?.into();
    let registry = ModuleRegistry::for_spec(spec);
    let of_root = registry.imports_of_files(&root, spec, spec_path);
    let mut pending: VecDeque<Arc<str>> = of_root.imported.iter().cloned().collect();
    let mut files = IndexMap::from([(root, of_root)]);
    while let Some(name) = pending.pop_front() {
        if files.contains_key(&name) {
            continue;
        }
        if let Some(file) = registry.file_imports(&name, spec_path) {
            pending.extend(file.imported.iter().cloned());
            files.insert(name, file);
        }
    }
    let nested: BTreeSet<Arc<str>> = files
        .values()
        .flat_map(|file| file.nested.iter().cloned())
        .collect();
    files
        .keys()
        .filter(|name| !nested.contains(*name))
        .filter_map(|name| circle_through(name, &files, &nested))
        .min_by_key(Vec::len)
}

/// The shortest circle of `files` from `start` back to it.
fn circle_through(
    start: &Arc<str>,
    files: &IndexMap<Arc<str>, FileImports>,
    nested: &BTreeSet<Arc<str>>,
) -> Option<Vec<Arc<str>>> {
    let mut importer: BTreeMap<&Arc<str>, &Arc<str>> = BTreeMap::new();
    let mut pending = VecDeque::from([start]);
    while let Some(current) = pending.pop_front() {
        let imported = files
            .get(current)
            .into_iter()
            .flat_map(|file| &file.imported);
        for name in imported.filter(|name| !nested.contains(*name)) {
            if name == start {
                let mut circle = vec![start.clone(), current.clone()];
                let mut last = current;
                while let Some(previous) = importer.get(last) {
                    circle.push((*previous).clone());
                    last = previous;
                }
                circle.reverse();
                return Some(circle);
            }
            if !importer.contains_key(name) {
                importer.insert(name, current);
                pending.push_back(name);
            }
        }
    }
    None
}

/// How many variables and definitions `spec` has, which only grow when a module it extends
/// is merged.
fn named(spec: &Spec) -> (usize, usize) {
    (spec.vars.len(), spec.definitions.len())
}

/// Defines each subexpression name the spec uses that does not select one, as
/// a definition failing at its first use with why, as SANY reports it: the
/// selectors name no part of the base's body, the base is a variable, a
/// constant or a definition without a body to select from, or nothing the
/// spec defines.
fn define_unselectable(spec: &mut Spec) {
    let unselectable: Vec<(Arc<str>, (usize, usize), String)> = spec
        .selections
        .iter()
        .filter(|(selection, _)| !selection.qualified)
        .filter_map(|(selection, site)| {
            let name = selection.name();
            let base = &selection.base;
            let message = match spec.definitions.get(&name).map(|(_, body)| body.as_ref()) {
                Some(Expr::Unparsed(unparsed)) => unparsed.message.clone(),
                Some(_) => return None,
                None if spec.vars.contains(base)
                    || spec.constants.contains(base)
                    || spec.definitions.contains_key(base) =>
                {
                    format!("cannot take subexpression of `{}`", name_shown(base))
                }
                None => format!("unknown operator `{}`", name_shown(base)),
            };
            Some((name, *site, message))
        })
        .collect();
    for (name, (line, column), message) in unselectable {
        let unparsed = UnparsedDefinition {
            name: name.clone(),
            file: None,
            line,
            column,
            message,
        };
        spec.definitions.insert(
            name,
            (Vec::new(), Arc::new(Expr::Unparsed(Arc::new(unparsed)))),
        );
    }
}

/// [`merge_extended_declarations`] of the root `spec`, whose parse gave
/// `warnings`, with the warnings that hold for the merged `spec`: those of its
/// last parse, which is a new one when it extends infix symbols its first parse
/// did not know (a use of `|` it extends fails to parse without them), and no
/// warning that a `/` is integer division where `spec` extends a definition of
/// `/`, such as the Reals module's.
pub fn merge_root_declarations(
    spec: &mut Spec,
    spec_path: &Path,
    warnings: Vec<crate::span::Spanned<String>>,
) -> (Vec<crate::span::Spanned<String>>, Result<(), String>) {
    let own_names = named(spec);
    let ReparsedMerge {
        warnings: reparse_warnings,
        merge_warnings,
        merged,
    } = merge_root_module(spec, MergeOf::Root, spec_path);
    if merged.is_ok() {
        if named(spec) != own_names {
            crate::primed_bindings::substitute_in_spec(spec);
        }
        define_unselectable(spec);
        crate::scopes::separate_names(spec);
    }
    let slash_defined = spec.infix_symbols.contains(&infix_key("/"));
    let warnings = reparse_warnings
        .unwrap_or(warnings)
        .into_iter()
        .filter(|warning| !(slash_defined && warning.value == parser::SLASH_DIVISION_WARNING))
        .chain(
            merge_warnings
                .into_iter()
                .map(|message| crate::span::Spanned::new(message, crate::span::Span::default())),
        )
        .collect();
    (warnings, merged)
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

/// `spec` parsed again from its text `content`, read from `source_path`, with
/// its uses of the built-in infix `symbols` applying the definitions it extends.
fn reparse_with_infix_symbols(
    spec: &Spec,
    content: &str,
    registry: &mut ModuleRegistry,
    spec_path: &Path,
    source_path: &Path,
    symbols: BTreeSet<Arc<str>>,
) -> Result<ParsedModule, String> {
    let file: Arc<str> = source_path.display().to_string().into();
    let symbols = spec.infix_symbols.iter().cloned().chain(symbols).collect();
    let path = spec.nested.as_ref().map(|scope| scope.path.clone());
    let name = path.unwrap_or_default();
    let (mut reparsed, warnings) = registry
        .parse_named(&name, content, &symbols, spec_path)
        .map_err(|e| format!("{file}: {e}"))?
        .ok_or_else(|| ModuleError::NotFound(name.clone()).describe(&name))?;
    registry.link(&mut reparsed, spec_path);
    registry.keep_first_instances(&mut reparsed, spec_path)?;
    registry.declare_enclosing_imports(&mut reparsed, spec_path);
    let writer = writer_name(&reparsed, source_path);
    registry.give_meanings_around(&writer, &mut reparsed, spec_path);
    reparsed.operator_overrides = spec.operator_overrides.clone();
    for (selection, site) in &spec.selections {
        reparsed
            .selections
            .entry(selection.clone())
            .or_insert(*site);
    }
    if source_path != spec_path {
        locate_unparsed(&mut reparsed, &file);
    }
    Ok((reparsed, warnings))
}

/// The modules `spec` reaches through `EXTENDS` and every `INSTANCE` (named,
/// parameterized, `LOCAL` or unnamed), transitively, as loaded by `resolver`.
fn module_closure(spec: &Spec, resolver: &mut InstanceResolver) -> Vec<(Arc<str>, SlashUses)> {
    let referenced = |module: &Spec| -> Vec<Arc<str>> {
        module
            .extends
            .iter()
            .chain(module.instances.iter().map(|inst| &inst.module_name))
            .cloned()
            .collect()
    };
    let mut pending = referenced(spec);
    let mut closure: Vec<(Arc<str>, SlashUses)> = Vec::new();
    while let Some(name) = pending.pop() {
        if resolver.registry.is_standard(&name, &resolver.spec_path)
            || closure.iter().any(|(seen, _)| *seen == name)
        {
            continue;
        }
        let spec_path = resolver.spec_path.clone();
        let loaded = resolver
            .registry
            .load_with_imported_symbols(&name, &spec_path);
        let Ok(module) = loaded else {
            continue;
        };
        let slash_uses = module.slash_uses;
        pending.extend(referenced(module));
        closure.push((name, slash_uses));
    }
    closure
}

/// What the modules that a module instances declare, by module.
type InstancedDeclarations = BTreeMap<Arc<str>, Arc<DeclaredNames>>;

/// A constant or variable that the instance at index `instance` of a module does not
/// substitute, and that the module does not declare or define before it.
struct MissingName {
    name: Arc<str>,
    instance: usize,
}

/// A line and column of a module.
type Site = (usize, usize);

/// The site of what is visible in the whole module.
const EVERYWHERE: Site = (0, 0);

/// The names that a module gets from those it extends and those it instances without a name,
/// the latter with the place and the module of each `INSTANCE`, in their order.
struct ImportedNames {
    extended: Vec<Arc<ScopeNames>>,
    instanced: Vec<(Site, Arc<str>, Arc<ScopeNames>)>,
}

fn substitution_error(inst: &InstanceDecl, path: &Path, message: String) -> String {
    let (line, column) = inst.site;
    format!("{}:{line}:{column}: {message}", path.display())
}

/// The error for a `WITH` in `module`, read from `path`, that names what the instanced module
/// does not declare or names it twice; otherwise the names that only an import can give.
fn missing_substitutions(
    module: &Spec,
    path: &Path,
    declarations: &InstancedDeclarations,
) -> Result<Vec<MissingName>, String> {
    let mut missing = Vec::new();
    let mut required: BTreeMap<&Arc<str>, RequiredNames> = BTreeMap::new();
    for (instance, inst) in module.instances.iter().enumerate() {
        let Some(declared) = declarations.get(&inst.module_name) else {
            continue;
        };
        let written = module.written_names.targets.get(&inst.site);
        let bound = module.written_names.bound.get(&inst.site);
        let mut targets: BTreeSet<&Arc<str>> = BTreeSet::new();
        for target in written.into_iter().flatten() {
            let shown = name_shown(target);
            if !declared.variables.contains(target) && !declared.constants.contains(target) {
                let message = format!(
                    "Identifier '{shown}' is not a legal target of a substitution. A legal target must be a declared CONSTANT or VARIABLE in the module being instantiated, {}",
                    inst.module_name
                );
                return Err(substitution_error(inst, path, message));
            }
            if !targets.insert(target) {
                let message =
                    format!("Multiple substitutions for symbol '{shown}' in substitution.");
                return Err(substitution_error(inst, path, message));
            }
        }
        let required = required.entry(&inst.module_name).or_insert_with(|| {
            let names = declared.constants.iter().chain(&declared.variables);
            RequiredNames::of(names, module)
        });
        let undefined = module.written_names.within.get(&inst.site).filter(|name| {
            let is_declared = module.written_names.declarations.contains_key(*name);
            !is_declared
                && required
                    .names
                    .iter()
                    .any(|required| required.name == **name)
        });
        if undefined.is_none() && required.are_visible_at(inst.site) {
            continue;
        }
        for required in &mut required.names {
            let is_visible = undefined != Some(&required.name)
                && required.visible_from.is_some_and(|site| site < inst.site);
            let is_unseen = !is_visible
                && required.missing_at.is_none_or(|site| inst.site < site)
                && !bound.is_some_and(|bound| bound.contains(&required.name))
                && !is_given_to(&required.name, inst, written);
            if is_unseen {
                required.missing_at = Some(inst.site);
                missing.push(MissingName {
                    name: required.name.clone(),
                    instance,
                });
            }
        }
    }
    Ok(missing)
}

/// What an instanced module declares.
struct RequiredNames {
    names: Vec<RequiredName>,
    /// The place from which all of them are.
    all_visible_from: Option<Site>,
}

struct RequiredName {
    name: Arc<str>,
    /// The place in the instancing module from which it is visible there without an import.
    visible_from: Option<Site>,
    /// The first `INSTANCE` found so far that leaves it out. If it is imported there, it is
    /// for every later one too.
    missing_at: Option<Site>,
}

impl RequiredNames {
    fn of<'a>(names: impl Iterator<Item = &'a Arc<str>>, module: &Spec) -> Self {
        let names: Vec<RequiredName> = names
            .map(|name| RequiredName {
                name: name.clone(),
                visible_from: visible_from(name, module),
                missing_at: None,
            })
            .collect();
        let all_visible_from = names.iter().try_fold(EVERYWHERE, |latest, required| {
            Some(latest.max(required.visible_from?))
        });
        Self {
            names,
            all_visible_from,
        }
    }

    fn are_visible_at(&self, site: Site) -> bool {
        self.all_visible_from.is_some_and(|from| from < site)
    }
}

/// Where in `module` the declaration or definition of `name` is that it writes or that is
/// visible around it.
fn visible_from(name: &Arc<str>, module: &Spec) -> Option<Site> {
    let declared = match module.written_names.declarations.get(name) {
        Some(site) => Some(*site),
        None => {
            (module.vars.contains(name) || module.constants.contains(name)).then_some(EVERYWHERE)
        }
    };
    let definition = module.definitions.contains_key(name).then(|| {
        let site = module.definition_sites.get(name);
        site.copied().unwrap_or(EVERYWHERE)
    });
    declared.into_iter().chain(definition).min()
}

/// Whether `inst`, with the names `written` in its `WITH`, substitutes `name`, or it is a
/// parameter of `inst`.
fn is_given_to(name: &Arc<str>, inst: &InstanceDecl, written: Option<&Vec<Arc<str>>>) -> bool {
    inst.params.contains(name) || written.is_some_and(|written| written.contains(name))
}

/// `inst`, written in `writer`, with each of the names `omitted` by its `WITH` that
/// is there an operator of a standard module given that operator, or what `replaced` has for it,
/// as `\o <- \o` would: it is no definition that could give it later, as those of `writer` do.
/// One that a `LET` or a parameter binds around `inst` is left to that binder.
fn with_standard_operators(
    inst: InstanceDecl,
    omitted: &[Arc<str>],
    writer: &Spec,
    replaced: &[(Arc<str>, Expr)],
) -> InstanceDecl {
    let bound = writer.written_names.bound.get(&inst.site);
    let given = omitted
        .iter()
        .filter(|key| !bound.is_some_and(|bound| bound.contains(*key)))
        .filter_map(|key| {
            let operator = standard_operator(key, writer)?;
            let replacement = replaced.iter().find(|(name, _)| name == key);
            Some((
                key.clone(),
                replacement.map_or(operator, |(_, by)| by.clone()),
            ))
        });
    InstanceDecl {
        substitutions: inst.substitutions.iter().cloned().chain(given).collect(),
        ..inst
    }
}

/// The paths of the modules nested in `module`, the module `name`, at any depth.
fn nested_module_paths(name: &str, module: &Spec) -> Vec<Arc<str>> {
    module
        .nested_modules
        .iter()
        .flat_map(|(inner, nested)| {
            let path: Arc<str> = format!("{name}!{inner}").into();
            let deeper = nested_module_paths(&path, nested);
            std::iter::once(path).chain(deeper)
        })
        .collect()
}

/// The modules that `spec`, read from `source_path`, imports or holds nested.
pub(crate) fn modules_of(spec: &Spec, source_path: &Path) -> Vec<Arc<str>> {
    let imported = spec.instances.iter().map(|inst| &inst.module_name);
    let nested = nested_module_paths(&writer_name(spec, source_path), spec);
    spec.extends
        .iter()
        .chain(imported)
        .cloned()
        .chain(nested)
        .collect()
}

/// The path of the module `spec`, which is read from `source_path`.
fn writer_name(spec: &Spec, source_path: &Path) -> Arc<str> {
    let stem = source_path.file_stem().and_then(|stem| stem.to_str());
    match &spec.nested {
        Some(scope) => scope.path.clone(),
        None => stem.unwrap_or_default().into(),
    }
}

/// The operator `name` of a standard module, where `module` reads it as that one.
fn standard_operator(name: &Arc<str>, module: &Spec) -> Option<Expr> {
    let is_own = module.infix_symbols.contains(name)
        || module.definitions.contains_key(name)
        || module.constants.contains(name)
        || module.vars.contains(name);
    if is_own {
        return None;
    }
    if crate::lexer::builtin_operator_arity(name).is_some() {
        let (params, body) = parser::builtin_definition(name)?;
        return Some(match params.is_empty() {
            true => body,
            false => Expr::Lambda(params, Box::new(body)),
        });
    }
    let (_, _, operator) = STANDARD_INFIX_OPERATORS
        .iter()
        .find(|(_, symbol, _)| infix_key(symbol) == *name)?;
    let params: [Arc<str>; 2] = ["lhs$".into(), "rhs$".into()];
    let [left, right] = params
        .each_ref()
        .map(|param| Box::new(Expr::Var(param.clone())));
    Some(Expr::Lambda(
        params.to_vec(),
        Box::new(operator(left, right)),
    ))
}

/// `module` with the instances it leaves out as repeated.
fn with_repeated_instances(module: &Spec) -> std::borrow::Cow<'_, Spec> {
    if module.written_names.repeated.is_empty() {
        return std::borrow::Cow::Borrowed(module);
    }
    let mut written = module.clone();
    written
        .instances
        .extend(module.written_names.repeated.iter().cloned());
    std::borrow::Cow::Owned(written)
}

/// The path of a module, `M!N`, as messages show it.
fn shown_path(path: &str) -> String {
    let names: Vec<&str> = crate::stdlib::base_module(path).rsplit('!').collect();
    names.join(" in ")
}

/// SANY's errors for an `INSTANCE` in `spec`, or in a module it reaches, whose `WITH` names
/// what the instanced module does not declare or names it twice, or that leaves out what
/// is not visible where the `INSTANCE` is written either.
fn reject_wrong_substitutions(
    spec: &Spec,
    source_path: &Path,
    resolver: &mut InstanceResolver,
) -> Result<(), String> {
    let written = with_repeated_instances(spec);
    let declarations = resolver.instanced_declarations(&written.instances);
    let missing = missing_substitutions(&written, source_path, &declarations)?;
    resolver.reject_missing(&written, source_path, &missing)?;
    let nested = spec
        .nested_modules
        .values()
        .filter_map(|module| Some(module.nested.as_ref()?.path.clone()));
    let mut pending: Vec<Arc<str>> = referenced_modules(spec).into_iter().chain(nested).collect();
    let mut seen: BTreeSet<Arc<str>> = BTreeSet::new();
    while let Some(name) = pending.pop() {
        if resolver.registry.is_standard(&name, &resolver.spec_path) || !seen.insert(name.clone()) {
            continue;
        }
        let spec_path = resolver.spec_path.clone();
        let loaded = resolver
            .registry
            .load_with_imported_symbols(&name, &spec_path);
        let Ok(module) = loaded else {
            continue;
        };
        pending.extend(referenced_modules(module));
        if module.instances.is_empty() && module.written_names.repeated.is_empty() {
            continue;
        }
        let module = with_repeated_instances(module).into_owned();
        let declarations = resolver.instanced_declarations(&module.instances);
        let path = resolver
            .registry
            .find_module(&name, &spec_path)
            .map_err(|error| error.describe(&name))?;
        let missing = missing_substitutions(&module, &path, &declarations)?;
        if !missing.is_empty() {
            resolver.reject_missing(&module, &path, &missing)?;
        }
    }
    Ok(())
}

/// The error for a `/` that `spec` or a module in its [`module_closure`] parsed
/// as integer division, where one of them defines `/` (Reals among them): no
/// definition reaches that use, as SANY reports it. A module whose use the
/// definitions it extends will resolve, when it is parsed again knowing them,
/// is not one.
fn reject_slash_out_of_scope(
    spec: &Spec,
    source_path: &Path,
    resolver: &mut InstanceResolver,
) -> Result<(), String> {
    let closure = module_closure(spec, resolver);
    if !spec.slash_uses.defined && !closure.iter().any(|(_, uses)| uses.defined) {
        return Ok(());
    }
    let located = |registry: &ModuleRegistry, path: &Path, span: crate::span::Span| {
        let file = path.display().to_string();
        let location = match registry.module_source(path) {
            Ok(content) => {
                let (line, column) = crate::source::Source::new(file.as_str(), content.as_str())
                    .line_char_col(span.start);
                format!("{file}:{line}:{column}")
            }
            Err(_) => file,
        };
        format!("{location}: {}", parser::SLASH_OUT_OF_SCOPE)
    };
    if let Some(span) = spec.slash_uses.integer_division {
        return Err(located(&resolver.registry, source_path, span));
    }
    for (name, uses) in &closure {
        let Some(span) = uses.integer_division else {
            continue;
        };
        let Some(module) = resolver.registry.get(name) else {
            continue;
        };
        let (extends, instances) = (module.extends.clone(), module.instances.clone());
        let around = module.nested.clone();
        let inherited = inherited_infix_symbols(
            &extends,
            around.as_deref(),
            &instances,
            &mut resolver.registry,
            source_path,
        );
        if inherited.contains(&infix_key("/")) {
            continue;
        }
        let path = resolver
            .registry
            .find_module(name, source_path)
            .map_err(|error| error.describe(name))?;
        return Err(
            ModuleError::ParseError(located(&resolver.registry, &path, span)).describe(name),
        );
    }
    Ok(())
}

/// The module whose imports are merged into it. What different merges copy from the modules
/// they instance can come together in one specification, so the copies of each have names of
/// their own.
#[derive(Clone, Copy)]
pub(crate) enum MergeOf<'a> {
    Root,
    /// The root module with the definitions that a cfg replaces as they are written.
    WrittenRoot,
    Module(&'a str),
    /// [`MergeOf::Module`] with the definitions that a cfg replaces as they are written.
    WrittenModule(&'a str),
}

impl MergeOf<'_> {
    fn mark(self) -> Arc<str> {
        let spaced = |module: &str| module.replace(['!', '.'], " ");
        match self {
            Self::Root => "".into(),
            Self::WrittenRoot => " written".into(),
            Self::Module(module) => format!(" of {}", spaced(module)).into(),
            Self::WrittenModule(module) => format!(" written of {}", spaced(module)).into(),
        }
    }
}

fn merge_module_declarations(
    spec: &mut Spec,
    merge: MergeOf,
    spec_path: &Path,
    source_path: &Path,
) -> Result<(), String> {
    merge_reparsing(spec, merge, spec_path, source_path).merged
}

/// [`merge_reparsing`] of the root `spec`, unless its files import each other in a circle.
fn merge_root_module(spec: &mut Spec, merge: MergeOf, spec_path: &Path) -> ReparsedMerge {
    sharing_module_parses(|| match file_circle(spec, spec_path) {
        Some(circle) => ReparsedMerge {
            warnings: None,
            merge_warnings: BTreeSet::new(),
            merged: Err(describe_circle(&circle)),
        },
        None => merge_reparsing(spec, merge, spec_path, spec_path),
    })
}

/// What one pass of [`merge_reparsing`] did with a module.
enum MergePass {
    Merged,
    /// The module was parsed again knowing the infix symbols it extends, with
    /// these warnings, and is merged by the next pass.
    Reparsed(Vec<crate::span::Spanned<String>>),
    /// The modules it loads were asked for subexpression names of their
    /// definitions the module uses, which the next pass loads them defining.
    Selected,
}

/// Whether a module was merged.
struct ReparsedMerge {
    /// The warnings of its last parse, when it had to be parsed again.
    warnings: Option<Vec<crate::span::Spanned<String>>>,
    /// The warnings of [`ModuleRegistry::keep_first_instances`] and
    /// [`ModuleRegistry::native_symbol_warnings`].
    merge_warnings: BTreeSet<String>,
    merged: Result<(), String>,
}

/// [`merge_module_declarations`], with the warnings of the module's last parse.
fn merge_reparsing(
    spec: &mut Spec,
    merge: MergeOf,
    spec_path: &Path,
    source_path: &Path,
) -> ReparsedMerge {
    let mut reparse_warnings = None;
    let mut merge_warnings = BTreeSet::new();
    let merged = loop {
        match merge_pass(spec, merge, spec_path, source_path, &mut merge_warnings) {
            Ok(MergePass::Merged) => break Ok(()),
            Ok(MergePass::Reparsed(warnings)) => reparse_warnings = Some(warnings),
            Ok(MergePass::Selected) => {}
            Err(error) => break Err(error),
        }
    };
    ReparsedMerge {
        warnings: reparse_warnings,
        merge_warnings,
        merged,
    }
}

fn merge_pass(
    spec: &mut Spec,
    merge: MergeOf,
    spec_path: &Path,
    source_path: &Path,
    warnings: &mut BTreeSet<String>,
) -> Result<MergePass, String> {
    let mut resolver = InstanceResolver::merging(merge, spec_path, ModuleRegistry::for_spec(spec));
    resolver.registry.link(spec, spec_path);
    warnings.extend(resolver.registry.keep_first_instances(spec, spec_path)?);
    let writer = writer_name(spec, source_path);
    resolver
        .registry
        .give_meanings_around(&writer, spec, spec_path);
    let omitted = resolver.omitted_operators(&spec.instances);
    let replaced = source_path
        .file_stem()
        .and_then(|stem| stem.to_str())
        .map_or_else(Vec::new, |root| resolver.replaced_for(root));
    spec.instances = std::mem::take(&mut spec.instances)
        .into_iter()
        .zip(&omitted)
        .map(|(inst, omitted)| with_standard_operators(inst, omitted, spec, &replaced))
        .collect();
    let mut visited = Vec::new();
    let mut declarations = Declarations {
        conflicts: resolver.conflicts(spec),
        ..Declarations::default()
    };
    for module in &spec.extends {
        collect_declarations(module, &mut resolver, &mut visited, &mut declarations)?;
    }
    let scope_vars: Vec<Arc<str>> = spec
        .vars
        .iter()
        .chain(&declarations.vars)
        .cloned()
        .collect();
    let own_names: BTreeSet<Arc<str>> = (spec.definitions.keys())
        .chain(spec.vars.iter().chain(&spec.constants))
        .chain(spec.instances.iter().filter_map(|inst| inst.alias.as_ref()))
        .cloned()
        .collect();
    let is_own = |name: &Arc<str>| own_names.contains(name);
    let extended = declarations.seen_through(&spec.extends, is_own);
    let is_definition = |link: &&Link| declarations.definitions.contains_key(&link.key);
    let own: Vec<(Arc<str>, Expr)> = (extended.iter().filter(is_definition))
        .map(Link::renaming)
        .chain(resolver.link_paths(extended.iter(), &declarations.instances, |key| key.clone()))
        .collect();
    let captured = captured_names(spec);
    let path = spec.nested.as_ref().map(|scope| scope.path.clone());
    let file = || source_path.file_stem()?.to_str().map(Arc::from);
    let root: Arc<str> = path.or_else(file).unwrap_or_default();
    let importer = Importer {
        name: &root,
        instances: &spec.instances,
        vars: &scope_vars,
        captured: &captured,
        scopes: &declarations.scopes,
        own: &own,
        is_seen: &|name| spec.definitions.contains_key(name),
        conflicts: &declarations.conflicts,
        merged: true,
    };
    let imports = resolver.imports(&importer, &mut Vec::new())?;
    resolver.reject_early_uses(spec, source_path, &imports.links)?;
    let mut requested: Vec<(Selection, (usize, usize))> = resolver
        .registry
        .requested_selections()
        .filter(|(selection, _)| !spec.selections.contains_key(*selection))
        .map(|(selection, site)| (selection.clone(), *site))
        .collect();
    module_closure(spec, &mut resolver);
    requested.extend(
        resolver
            .registry
            .requested_selections()
            .filter(|(selection, _)| selection.qualified)
            .filter(|(selection, _)| !spec.selections.contains_key(*selection))
            .map(|(selection, site)| (selection.clone(), *site)),
    );
    if !requested.is_empty() {
        spec.selections.extend(requested);
        return Ok(MergePass::Selected);
    }
    declarations.import(&imports, imports.links.iter());
    let is_conflict = |link: &&Link| declarations.conflicts.contains(&link.name);
    let of_instances = imports.links.iter().filter(is_conflict);
    let seen = first_links(extended.iter().chain(of_instances), is_own);
    declarations.show(&seen);

    let source = resolver.registry.module_source(source_path);
    let constants = match source {
        Ok(_) if spec.has_side_effect() => imported_constants(
            &spec.definitions,
            &spec.vars,
            &declarations,
            &spec.operator_overrides,
        ),
        Ok(_)
            if resolver
                .registry
                .modules
                .values()
                .any(Spec::has_side_effect) =>
        {
            BTreeSet::from([crate::ast::SIDE_EFFECT_KEY.into()])
        }
        _ => BTreeSet::new(),
    };
    let inherited: BTreeSet<Arc<str>> = inherited_infix_symbols(
        &spec.extends,
        spec.nested.as_deref(),
        &spec.instances,
        &mut resolver.registry,
        spec_path,
    )
    .into_iter()
    .chain(constants)
    .chain(random_constants(
        &spec.definitions,
        &spec.vars,
        &declarations,
        spec.chooses_at_random() || resolver.registry.has_random_choice(),
    ))
    .chain(resolver.registry.replaced_book_modules(&root, spec_path))
    .filter(|symbol| !spec.infix_symbols.contains(symbol))
    .collect();
    if !inherited.is_empty() {
        let content = source.map_err(|error| format!("{}: {error}", source_path.display()))?;
        let mut registry = ModuleRegistry::for_spec(spec);
        let (reparsed, warnings) = reparse_with_infix_symbols(
            spec,
            &content,
            &mut registry,
            spec_path,
            source_path,
            inherited,
        )?;
        *spec = reparsed;
        return Ok(MergePass::Reparsed(warnings));
    }
    warnings.extend(resolver.registry.native_symbol_warnings(&root, spec));
    reject_slash_out_of_scope(spec, source_path, &mut resolver)?;
    reject_wrong_substitutions(spec, source_path, &mut resolver)?;
    spec.infix_symbols
        .extend(resolver.registry.selected_operator_keys());

    let is_seen = |link: &&Link| {
        let mut same_name = seen.iter().filter(|first| first.name == link.name);
        same_name.next().is_none_or(|first| first.key == link.key)
    };
    let links = imports.links.iter().filter(is_seen);
    let imported = imported_definitions(&imports, links, &spec.definitions);
    for inst in spec
        .instances
        .iter_mut()
        .filter(|inst| inst.alias.is_some())
    {
        *inst = resolver.in_scope(&root, inst, &imported, &[], &declarations.scopes);
    }
    declarations.add(
        &spec.vars,
        &spec.constants,
        &spec.constant_operators,
        &spec.definitions,
        &spec.operator_arities,
        &spec.written_conjuncts,
    );
    spec.vars = declarations.vars;
    spec.constants = declarations.constants;
    spec.constant_operators = declarations.constant_operators;
    spec.assumes = declarations
        .assumes
        .into_iter()
        .chain(spec.assumes.drain(..))
        .collect();
    spec.assume_sites = declarations
        .assume_sites
        .into_iter()
        .chain(spec.assume_sites.drain(..))
        .collect();
    spec.definitions = declarations.definitions;
    replace_held_copies(spec, source_path);
    spec.operator_arities = declarations.operator_arities;
    spec.written_conjuncts = declarations.written_conjuncts;
    spec.theorem_names.extend(declarations.theorem_names);
    for inst in declarations.instances {
        if !spec.instances.iter().any(|own| own.alias == inst.alias) {
            spec.instances.push(InstanceDecl {
                site: (0, 0),
                ..inst
            });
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
                site: (0, 0),
            });
        }
    }
    Ok(MergePass::Merged)
}

/// Points the definitions the module `spec` (read from `source_path`) holds as
/// copies, through an `INSTANCE` with substitutions, at their cfg replacement
/// when one replaces the copy (`Op <- [M] Def` with `M` this module, or a
/// module whose copy this one holds in turn): as in TLC, the copy is replaced
/// for every use of it, `I!Op` included, while the definition it copies is not.
fn replace_held_copies(spec: &mut Spec, source_path: &Path) {
    if spec.nested.is_some() {
        return;
    }
    let Some(module) = source_path.file_stem().and_then(|stem| stem.to_str()) else {
        return;
    };
    for (name, replacements) in &spec.operator_overrides {
        let Some(replaced) = parser::replacement_in(replacements, module)
            .filter(|replaced| replaced.home.is_some() && !replaced.names_for_root)
        else {
            continue;
        };
        if let Some((params, body)) = spec.definitions.get_mut(name) {
            *body = Arc::new(crate::config::replacement_call(&replaced.target, params));
        }
    }
}

/// `spec` naming each module that it, read from `spec_path`, sees nested in
/// one it extends by its path, as the merge of its declarations does.
pub fn link_nested_modules(mut spec: Spec, spec_path: &Path) -> Spec {
    ModuleRegistry::new().link(&mut spec, spec_path);
    spec
}

/// The definitions of a name that a module gets from those it extends and instances
/// ([`Loader::definition_chain`]).
#[derive(Default)]
struct ImportedChain {
    definitions: Vec<Option<Arc<str>>>,
    /// Whether a `LOCAL INSTANCE` brings them in, so that the modules importing this one do
    /// not see them.
    is_local: bool,
}

/// Where a definition that a module gets from others is held, and the module that SANY
/// says it is originally defined in: the one that writes it, or the last to
/// substitute something in it.
#[derive(Clone)]
struct HeldDefinition {
    holder: Arc<str>,
    origin: Arc<str>,
    /// Whether it comes by a `LOCAL INSTANCE`, so no module importing the holder gets it.
    is_local: bool,
    /// Whether it is the native one of a standard module.
    is_native: bool,
}

impl HeldDefinition {
    /// The module of the spec that holds the definition, `None` when it is the one of a
    /// standard module.
    fn spec_module(self) -> Option<Arc<str>> {
        (!self.is_native).then_some(self.holder)
    }
}

/// The modules of the spec whose root module is `spec`: those it extends and
/// instances, transitively, standard modules included, as TLC lists the modules a
/// cfg directive scoped to a module (`Op <- [M] Def`) can name.
pub(crate) struct SpecModules {
    registry: ModuleRegistry,
    spec_path: PathBuf,
    modules: Vec<Arc<str>>,
    /// What [`Self::imported_home`] found for a name and a module as others import it,
    /// which leaves out what it gets by a `LOCAL INSTANCE`.
    homes: BTreeMap<(Arc<str>, Arc<str>), Option<HeldDefinition>>,
}

impl SpecModules {
    /// The modules of the spec, in the order SANY processes them: a module
    /// after the modules it extends, then those it instances, in the order it
    /// names them.
    pub(crate) fn new(spec: &Spec, spec_path: &Path) -> Self {
        let mut found = Self::unlisted(spec_path);
        for module in spec_modules(spec) {
            found.visit(module, &mut Vec::new());
        }
        found
    }

    /// The modules found next to `spec_path`, none of them listed yet.
    fn unlisted(spec_path: &Path) -> Self {
        Self {
            registry: ModuleRegistry::new(),
            spec_path: spec_path.to_path_buf(),
            modules: Vec::new(),
            homes: BTreeMap::new(),
        }
    }

    fn visit(&mut self, module: Arc<str>, visiting: &mut Vec<Arc<str>>) {
        if self.modules.contains(&module) || visiting.contains(&module) {
            return;
        }
        let used = match self.registry.is_standard(&module, &self.spec_path) {
            true => crate::stdlib::modules_used_by(&module)
                .iter()
                .map(|used| Arc::from(*used))
                .collect(),
            false => self
                .registry
                .load(&module, &self.spec_path)
                .map(spec_modules)
                .unwrap_or_default(),
        };
        visiting.push(module.clone());
        for used in used {
            self.visit(used, visiting);
        }
        visiting.pop();
        self.modules.push(module);
    }

    pub(crate) fn contains(&self, module: &str) -> bool {
        self.modules.iter().any(|known| known.as_ref() == module)
    }

    /// The texts of the files that the modules other than the standard ones are read from, without
    /// that of the root module, or `None` when one cannot be read.
    pub(crate) fn texts(&self) -> Option<Vec<String>> {
        let is_read = |module: &&Arc<str>| !self.registry.is_standard(module, &self.spec_path);
        let files = (self.modules.iter().filter(is_read))
            .map(|module| self.registry.find_module(module, &self.spec_path).ok())
            .collect::<Option<BTreeSet<PathBuf>>>()?;
        (files.iter().filter(|file| **file != self.spec_path))
            .map(|file| self.registry.module_source(file).ok())
            .collect()
    }

    /// The place of `module` in the order SANY processes the modules.
    pub(crate) fn rank(&self, module: &str) -> Option<usize> {
        self.modules
            .iter()
            .position(|known| known.as_ref() == module)
    }

    /// The module whose text writes the definition of `name` that `module`
    /// reaches, when that definition takes no parameters and is a number or
    /// string literal.
    fn literal_writer(&mut self, module: &str, name: &str) -> Option<Arc<str>> {
        let writer = self.definition_chain(module, name).pop()??;
        let (params, body) = self.load(&writer)?.definitions.get(name)?;
        let literal = matches!(
            body.as_ref(),
            Expr::Lit(crate::ast::Value::Int(_) | crate::ast::Value::Str(_))
        );
        (params.is_empty() && literal).then_some(writer)
    }

    /// The module `module` loaded, `None` for a standard module or one that does
    /// not load.
    fn load(&mut self, module: &str) -> Option<&Spec> {
        if self.registry.is_standard(module, &self.spec_path) {
            return None;
        }
        self.registry.load(module, &self.spec_path).ok()
    }

    /// Whether `module` declares `name` a `CONSTANT`.
    pub(crate) fn declares_constant(&mut self, module: &str, name: &str) -> bool {
        self.load(module)
            .is_some_and(|loaded| loaded.constants.iter().any(|c| c.as_ref() == name))
    }

    /// The parameters of the definition of `name` written in `module`.
    pub(crate) fn parameter_count(&mut self, module: &str, name: &str) -> Option<usize> {
        self.load(module)
            .and_then(|loaded| loaded.definitions.get(name))
            .map(|(params, _)| params.len())
    }

    /// Whether `module` has no constants or variables, not even through the modules it
    /// extends: an `INSTANCE` of it then substitutes nothing.
    fn is_parameter_free(&mut self, module: &str) -> bool {
        let declared = self
            .registry
            .exported_names(&Arc::from(module), &self.spec_path);
        declared.constants.is_empty() && declared.variables.is_empty()
    }

    /// The module holding the definition of `name` that `module` sees: `module`
    /// itself when it defines `name` or has a copy of its own, else the one it extends
    /// or instances without a name. `None` for the built-in operator of a standard
    /// module, and when `module` sees no definition.
    fn home_seen_by(&mut self, module: &str, name: &str) -> Option<Arc<str>> {
        let loaded = self.load(module)?;
        if loaded.definitions.contains_key(name) {
            return Some(Arc::from(module));
        }
        let (extends, instances) = (loaded.extends.clone(), loaded.instances.clone());
        let visiting = &mut vec![Arc::from(module)];
        self.imported_home(&Arc::from(module), &extends, &instances, name, visiting)
            .and_then(HeldDefinition::spec_module)
    }

    /// [`Self::home_seen_by`] for the root module `root`, named `root_name`.
    pub(crate) fn home_seen_by_root(
        &mut self,
        root: &Spec,
        root_name: &Arc<str>,
        name: &str,
    ) -> Option<Arc<str>> {
        let visiting = &mut vec![root_name.clone()];
        self.imported_home(root_name, &root.extends, &root.instances, name, visiting)
            .and_then(HeldDefinition::spec_module)
    }

    /// Whether the root module `root`, named `root_name`, imports a definition of `name`.
    pub(crate) fn root_imports(&mut self, root: &Spec, root_name: &Arc<str>, name: &str) -> bool {
        let visiting = &mut vec![root_name.clone()];
        self.imported_home(root_name, &root.extends, &root.instances, name, visiting)
            .is_some()
    }

    /// The definition of `name` that `module` gets from those it extends and instances
    /// without a name. As in SANY, `module` holds a copy of its own when the `INSTANCE` is
    /// `LOCAL`, or when both the instanced module and the one the definition comes from
    /// have constants or variables; else it shares the definition. Of a definition that
    /// arrives in several ways, the first counts.
    fn imported_home(
        &mut self,
        module: &Arc<str>,
        extends: &[Arc<str>],
        instances: &[InstanceDecl],
        name: &str,
        visiting: &mut Vec<Arc<str>>,
    ) -> Option<HeldDefinition> {
        let shared = extends.iter().map(|module| (module, None));
        let instanced = instances
            .iter()
            .filter(|inst| inst.alias.is_none())
            .map(|inst| (&inst.module_name, Some(inst.local)));
        let mut home: Option<HeldDefinition> = None;
        for (imported, instance) in shared.chain(instanced) {
            if visiting.contains(imported) {
                continue;
            }
            let written_in = |module: &Arc<str>| HeldDefinition {
                holder: module.clone(),
                origin: module.clone(),
                is_local: false,
                is_native: false,
            };
            let found = if self.registry.is_standard(imported, &self.spec_path) {
                crate::stdlib::definition_seen_through(imported, name).map(|writer| {
                    HeldDefinition {
                        is_native: true,
                        ..written_in(&Arc::from(writer))
                    }
                })
            } else if let Some(loaded) = self.load(imported)
                && loaded.definitions.contains_key(name)
            {
                (!loaded.defines_local(name)).then(|| written_in(imported))
            } else {
                let Some(loaded) = self.load(imported) else {
                    continue;
                };
                let (extends, instances) = (loaded.extends.clone(), loaded.instances.clone());
                let key = (imported.clone(), Arc::from(name));
                match self.homes.get(&key) {
                    Some(known) => known.clone(),
                    None => {
                        visiting.push(imported.clone());
                        let found = self
                            .imported_home(imported, &extends, &instances, name, visiting)
                            .filter(|found| !found.is_local);
                        visiting.pop();
                        self.homes.insert(key, found.clone());
                        found
                    }
                }
            };
            let Some(found) = found.filter(|_| home.is_none()) else {
                continue;
            };
            let is_substituted = instance.is_some()
                && !self.is_parameter_free(imported)
                && !self.is_parameter_free(&found.origin);
            home = Some(match (is_substituted, instance) {
                (true, _) => HeldDefinition {
                    holder: module.clone(),
                    origin: module.clone(),
                    is_local: instance == Some(true),
                    is_native: false,
                },
                (false, Some(true)) => HeldDefinition {
                    holder: module.clone(),
                    is_local: true,
                    is_native: false,
                    ..found
                },
                _ => found,
            });
        }
        home
    }

    /// The modules other than the root whose uses of `name` refer to its
    /// definition in `home` (`None`: the built-in operator).
    pub(crate) fn users(&mut self, name: &str, home: Option<&Arc<str>>) -> BTreeSet<Arc<str>> {
        let modules = self.modules.clone();
        modules
            .into_iter()
            .filter(|module| {
                !self.registry.is_standard(module, &self.spec_path)
                    && !self.declares_constant(module, name)
                    && self.home_seen_by(module, name).as_ref() == home
                    && (home.is_some() || self.imports(module, name))
            })
            .collect()
    }

    /// Whether `module` itself imports a definition of `name`.
    fn imports(&mut self, module: &Arc<str>, name: &str) -> bool {
        let Some(loaded) = self.load(module) else {
            return false;
        };
        let (extends, instances) = (loaded.extends.clone(), loaded.instances.clone());
        self.imported_home(
            module,
            &extends,
            &instances,
            name,
            &mut vec![module.clone()],
        )
        .is_some()
    }

    /// The nested modules, outer ones first, that see the built-in operator `name` in a
    /// module around them, by an import written before them. As in SANY, such a module keeps
    /// that definition also when it instances another, but not when it extends one.
    pub(crate) fn seeing_around(&mut self, name: &str) -> Vec<Arc<str>> {
        let modules = self.modules.clone();
        let mut seeing: Vec<Arc<str>> = modules
            .into_iter()
            .filter(|module| {
                let Some((extended, extends, instances)) = self.load(module).and_then(|loaded| {
                    let scope = loaded.nested.as_ref()?;
                    let (extends, instances) = (scope.extends.clone(), scope.instances.clone());
                    Some((loaded.extends.clone(), extends, instances))
                }) else {
                    return false;
                };
                let mut imports = |extends: &[Arc<str>], instances: &[InstanceDecl]| {
                    let visiting = &mut vec![module.clone()];
                    self.imported_home(module, extends, instances, name, visiting)
                        .is_some()
                };
                !imports(&extended, &[]) && imports(&extends, &instances)
            })
            .collect();
        seeing.sort_by_key(|module| module.matches('!').count());
        seeing
    }

    /// The definitions of `name` the module `module` reaches, nearest first, as
    /// TLC builds them: a module extending another, or instancing it without
    /// substituting anything, shares its definition; one instancing it with
    /// substitutions holds a copy of it, which a replacement of the copy changes
    /// and a replacement of what it copies changes too. The last is the module
    /// whose text defines `name`, `None` for a built-in operator. Empty when
    /// `module` reaches no definition of `name`.
    pub(crate) fn definition_chain(&mut self, module: &str, name: &str) -> Vec<Option<Arc<str>>> {
        if self.registry.is_standard(module, &self.spec_path) {
            return match crate::parser::builtin_arity(name) {
                Some(_) => vec![None],
                None => Vec::new(),
            };
        }
        let Some(loaded) = self.load(module) else {
            return Vec::new();
        };
        let defines = loaded.definitions.contains_key(name);
        let declares = loaded.constants.iter().any(|c| c.as_ref() == name);
        let (extends, instances) = (loaded.extends.clone(), loaded.instances.clone());
        if declares {
            return Vec::new();
        }
        if defines {
            return vec![Some(Arc::from(module))];
        }
        self.imported_chain(
            module,
            &extends,
            &instances,
            name,
            &mut vec![Arc::from(module)],
        )
        .definitions
    }

    /// [`Self::definition_chain`] for the root module `root`, named `root_name`.
    pub(crate) fn root_definition_chain(
        &mut self,
        root: &Spec,
        root_name: &Arc<str>,
        name: &str,
    ) -> Vec<Option<Arc<str>>> {
        if root.constants.iter().any(|c| c.as_ref() == name) {
            return Vec::new();
        }
        if root.definitions.contains_key(name) {
            return vec![Some(root_name.clone())];
        }
        self.imported_chain(
            root_name,
            &root.extends,
            &root.instances,
            name,
            &mut vec![root_name.clone()],
        )
        .definitions
    }

    fn imported_chain(
        &mut self,
        module: &str,
        extends: &[Arc<str>],
        instances: &[InstanceDecl],
        name: &str,
        visiting: &mut Vec<Arc<str>>,
    ) -> ImportedChain {
        let shared = extends.iter().map(|module| (module, None));
        let instanced = instances
            .iter()
            .filter(|inst| inst.alias.is_none())
            .map(|inst| (&inst.module_name, Some(inst.local)));
        let mut chain = ImportedChain::default();
        for (imported, instance) in shared.chain(instanced) {
            if visiting.contains(imported) {
                continue;
            }
            let reached = if self.registry.is_standard(imported, &self.spec_path) {
                match crate::stdlib::definition_seen_through(imported, name) {
                    Some(_) => vec![None],
                    None => Vec::new(),
                }
            } else {
                let Some(loaded) = self.load(imported) else {
                    continue;
                };
                let defines = loaded.definitions.contains_key(name);
                let hides = loaded.defines_local(name)
                    || loaded.constants.iter().any(|c| c.as_ref() == name);
                let (next_extends, next_instances) =
                    (loaded.extends.clone(), loaded.instances.clone());
                let reached = match (hides, defines) {
                    (true, _) => Vec::new(),
                    (false, true) => vec![Some(imported.clone())],
                    (false, false) => {
                        visiting.push(imported.clone());
                        let reached = self.imported_chain(
                            imported,
                            &next_extends,
                            &next_instances,
                            name,
                            visiting,
                        );
                        visiting.pop();
                        match reached.is_local {
                            true => Vec::new(),
                            false => reached.definitions,
                        }
                    }
                };
                let is_copied = instance.is_some()
                    && !self.is_parameter_free(imported)
                    && matches!(reached.first(), Some(Some(origin)) if !self.is_parameter_free(origin));
                if is_copied {
                    std::iter::once(Some(Arc::from(module)))
                        .chain(reached)
                        .collect()
                } else {
                    reached
                }
            };
            if chain.definitions.is_empty() && !reached.is_empty() {
                chain = ImportedChain {
                    definitions: reached,
                    is_local: instance == Some(true),
                };
            }
        }
        chain
    }

    /// The nested modules that see `name` in one around them.
    pub(crate) fn capturing(&mut self, name: &str) -> Vec<Arc<str>> {
        let modules = self.modules.clone();
        modules
            .into_iter()
            .filter(|module| {
                self.load(module)
                    .is_some_and(|loaded| captured_names(loaded).contains(name))
            })
            .collect()
    }

    /// The modules other than the root whose uses of `name` reach its
    /// definition in `home`, the copy it holds or the definition it is written
    /// in (`None`: the built-in operator), per [`Self::definition_chain`].
    pub(crate) fn reaching(&mut self, name: &str, home: Option<&Arc<str>>) -> BTreeSet<Arc<str>> {
        let modules = self.modules.clone();
        let home = home.cloned();
        modules
            .into_iter()
            .filter(|module| {
                !self.registry.is_standard(module, &self.spec_path)
                    && self.definition_chain(module, name).contains(&home)
            })
            .collect()
    }
}

/// The modules that `spec` names and those nested in it, whether or not it uses
/// them: what they name belongs to the spec too.
fn spec_modules(spec: &Spec) -> Vec<Arc<str>> {
    let nested = spec
        .nested_modules
        .values()
        .filter_map(|module| Some(module.nested.as_ref()?.path.clone()));
    let mut modules = used_modules(&spec.extends, &spec.instances);
    modules.extend(nested);
    modules
}

fn used_modules(extends: &[Arc<str>], instances: &[InstanceDecl]) -> Vec<Arc<str>> {
    extends
        .iter()
        .chain(instances.iter().map(|inst| &inst.module_name))
        .cloned()
        .collect()
}

pub fn module_parse_errors(spec: &Spec, spec_path: &Path) -> Vec<String> {
    let root = spec_path.file_stem().map(|stem| stem.to_string_lossy());
    let mut registry = ModuleRegistry::new();
    let mut pending = referenced_modules(spec);
    let mut seen: BTreeSet<Arc<str>> = BTreeSet::new();
    let mut errors = Vec::new();
    while let Some(module) = pending.pop() {
        if registry.is_standard(&module, spec_path)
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

/// The shortest cycle of modules importing each other, by `EXTENDS` or
/// `INSTANCE` as their files write it, from `module` back to it: a module's
/// named instances include those of the modules it extends, so a cycle found
/// through them passes through modules that only the `EXTENDS` show.
pub fn import_cycle(module: &Arc<str>, spec_path: &Path) -> Option<Vec<Arc<str>>> {
    let mut registry = ModuleRegistry::new();
    let mut importer: BTreeMap<Arc<str>, Arc<str>> = BTreeMap::new();
    let mut pending = VecDeque::from([module.clone()]);
    while let Some(current) = pending.pop_front() {
        let Ok(loaded) = registry.load(&current, spec_path) else {
            continue;
        };
        for imported in used_modules(&loaded.extends, &loaded.instances) {
            if imported == *module {
                let mut cycle = vec![module.clone(), current.clone()];
                while let Some(previous) = importer.get(cycle.last()?) {
                    cycle.push(previous.clone());
                }
                cycle.reverse();
                return Some(cycle);
            }
            if !registry.is_standard(&imported, spec_path) && !importer.contains_key(&imported) {
                importer.insert(imported.clone(), current.clone());
                pending.push_back(imported);
            }
        }
    }
    None
}

fn referenced_modules(spec: &Spec) -> Vec<Arc<str>> {
    spec.extends
        .iter()
        .chain(spec.instances.iter().map(|inst| &inst.module_name))
        .rev()
        .cloned()
        .collect()
}

/// The instances of `module` that the modules importing it see.
fn public_instances(module: &Spec) -> Vec<InstanceDecl> {
    let is_public = |inst: &&InstanceDecl| !inst.local;
    module.instances.iter().filter(is_public).cloned().collect()
}

#[derive(Default)]
struct Declarations {
    vars: Vec<Arc<str>>,
    constants: Vec<Arc<str>>,
    constant_operators: BTreeMap<Arc<str>, usize>,
    definitions: DefinitionMap,
    operator_arities: BTreeMap<Arc<str>, Option<usize>>,
    written_conjuncts: BTreeMap<Arc<str>, Vec<crate::ast::WrittenConjunct>>,
    instances: Vec<InstanceDecl>,
    theorem_names: std::collections::BTreeSet<Arc<str>>,
    assumes: Vec<Expr>,
    assume_sites: Vec<crate::ast::AssumeSite>,
    scopes: Scopes,
    /// The names that more than one of the modules defines ([`InstanceResolver::conflicts`]).
    /// Each definition is kept under a key, and every module uses the one that it sees.
    conflicts: BTreeSet<Arc<str>>,
    /// What each module shows of the `conflicts` to those importing it.
    shown: BTreeMap<Arc<str>, Vec<Link>>,
}

/// For each module, what replaces the names it sees that the module extending
/// it does not see under the same name: the modules nested in it refer to them.
type Scopes = BTreeMap<Arc<str>, Vec<(Arc<str>, Expr)>>;

/// What replaces the names that the module at the path `module`, written in the
/// extended modules around it, sees of them ([`Scopes`]), and every meaning that a module in
/// `scopes` gives for a [`crate::ast::around_key`], which the modules nested in others get too.
fn scope_around(scopes: &Scopes, module: &str) -> Vec<(Arc<str>, Expr)> {
    let mut around = Vec::new();
    let mut path = module;
    while let Some((outer, _)) = path.rsplit_once('!') {
        around.extend(scopes.get(outer).into_iter().flatten().cloned());
        path = outer;
    }
    let is_meaning = |(name, _): &&(Arc<str>, Expr)| crate::ast::name_around(name).is_some();
    around.extend(scopes.values().flatten().filter(is_meaning).cloned());
    around
}

/// The first link of each name in `links`, but for the names that `is_hidden` holds for. Of a
/// name that a module gets in several ways, the first counts, as in TLC.
fn first_links<'a>(
    links: impl IntoIterator<Item = &'a Link>,
    is_hidden: impl Fn(&Arc<str>) -> bool,
) -> Vec<Link> {
    let mut first: Vec<Link> = Vec::new();
    for link in links {
        if !is_hidden(&link.name) && !first.iter().any(|earlier| earlier.name == link.name) {
            first.push(link.clone());
        }
    }
    first
}

impl Declarations {
    /// The definitions of the `conflicts` that a module extending `extends` gets from them.
    fn seen_through(
        &self,
        extends: &[Arc<str>],
        is_hidden: impl Fn(&Arc<str>) -> bool,
    ) -> Vec<Link> {
        let shown = extends
            .iter()
            .filter_map(|extended| self.shown.get(extended));
        first_links(shown.flatten(), is_hidden)
    }

    /// Gives the names of `links` the definitions and named instances that are kept under
    /// their keys.
    fn show(&mut self, links: &[Link]) {
        for Link {
            name, key, theorem, ..
        } in links
        {
            if let Some(definition) = self.definitions.get(key).cloned() {
                self.definitions.insert(name.clone(), definition);
                match self.operator_arities.get(key).cloned() {
                    Some(arity) => self.operator_arities.insert(name.clone(), arity),
                    None => self.operator_arities.remove(name),
                };
                match self.written_conjuncts.get(key).cloned() {
                    Some(names) => self.written_conjuncts.insert(name.clone(), names),
                    None => self.written_conjuncts.remove(name),
                };
                match theorem {
                    true => self.theorem_names.insert(name.clone()),
                    false => self.theorem_names.remove(name),
                };
            }
            let is_kept = |inst: &&InstanceDecl| inst.alias.as_ref() == Some(key);
            if let Some(kept) = self.instances.iter().find(is_kept).cloned() {
                self.instances
                    .retain(|inst| inst.alias.as_ref() != Some(name));
                self.instances.push(InstanceDecl {
                    alias: Some(name.clone()),
                    ..kept
                });
            }
        }
    }

    fn add(
        &mut self,
        vars: &[Arc<str>],
        constants: &[Arc<str>],
        constant_operators: &BTreeMap<Arc<str>, usize>,
        definitions: &DefinitionMap,
        operator_arities: &BTreeMap<Arc<str>, Option<usize>>,
        written_conjuncts: &BTreeMap<Arc<str>, Vec<crate::ast::WrittenConjunct>>,
    ) {
        for (name, definition) in definitions {
            self.theorem_names.remove(name);
            self.definitions.insert(name.clone(), definition.clone());
            match operator_arities.get(name) {
                Some(arguments) => self.operator_arities.insert(name.clone(), *arguments),
                None => self.operator_arities.remove(name),
            };
            match written_conjuncts.get(name) {
                Some(names) => self.written_conjuncts.insert(name.clone(), names.clone()),
                None => self.written_conjuncts.remove(name),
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
        self.constant_operators.extend(
            constant_operators
                .iter()
                .map(|(name, arity)| (name.clone(), *arity)),
        );
    }

    fn import<'a>(&mut self, imports: &Imports, visible: impl Iterator<Item = &'a Link>) {
        self.definitions.extend(imports.scoped.clone());
        self.instances.extend(imports.instances.iter().cloned());
        for link in visible {
            if let Some(definition) = imports.scoped.get(&link.key) {
                self.operator_arities.remove(&link.name);
                self.written_conjuncts.remove(&link.name);
                self.definitions
                    .insert(link.name.clone(), definition.clone());
                if link.theorem {
                    self.theorem_names.insert(link.name.clone());
                } else {
                    self.theorem_names.remove(&link.name);
                }
            } else if let Some(named) = imports
                .instances
                .iter()
                .find(|inst| inst.alias.as_ref() == Some(&link.key))
                && !declares_instance(&self.instances, &link.name)
            {
                self.instances.push(InstanceDecl {
                    alias: Some(link.name.clone()),
                    ..named.clone()
                });
            }
        }
    }
}

/// The [`random_constant_key`](crate::ast::random_constant_key) of each definition of a module
/// with the variables `vars` that makes a random choice and is a constant but was not parsed as
/// one, because it uses other definitions, those of `declarations` included. With one of them
/// comes [`RANDOM_KEY`](crate::ast::RANDOM_KEY). There are none in a specification that never
/// `chooses` at random.
fn random_constants(
    definitions: &DefinitionMap,
    vars: &[Arc<str>],
    declarations: &Declarations,
    chooses: bool,
) -> BTreeSet<Arc<str>> {
    if !chooses {
        return BTreeSet::new();
    }
    let all_vars: Vec<Arc<str>> = vars.iter().chain(&declarations.vars).cloned().collect();
    let mut all = declarations.definitions.clone();
    all.extend(
        definitions
            .iter()
            .map(|(name, definition)| (name.clone(), definition.clone())),
    );
    let mut keys: BTreeSet<Arc<str>> = definitions
        .iter()
        .filter(|(_, (params, body))| {
            params.is_empty() && crate::eval::is_random_constant(body, &all_vars, &all)
        })
        .map(|(name, _)| crate::ast::random_constant_key(name))
        .collect();
    if !keys.is_empty() {
        keys.insert(crate::ast::RANDOM_KEY.into());
    }
    keys
}

/// The names of `declarations` that the definitions of a module with the variables `vars` use
/// that can be constants, also those that the cfg replaces by one of `overrides`, by their [`imported_constant_key`](crate::ast::imported_constant_key)
/// or, if they cannot be told to be constants, [`imported_candidate_key`].
///
/// [`imported_candidate_key`]: crate::ast::imported_candidate_key
///
/// The module has to be parsed knowing them when one of these constants has no parameters and
/// can branch: the parser tells the use of such a definition from the formula it is defined
/// as. A root module given as text, without a file, is not parsed again for them.
fn imported_constants(
    definitions: &DefinitionMap,
    vars: &[Arc<str>],
    declarations: &Declarations,
    overrides: &parser::OperatorOverrides,
) -> BTreeSet<Arc<str>> {
    let is_imported = |name: &Arc<str>| {
        !definitions.contains_key(name)
            && (declarations.definitions.contains_key(name)
                || declarations.constants.contains(name))
    };
    let replaced_by = |target: &Arc<str>| {
        let is_replaced = |replacements: &[parser::Override]| {
            crate::config::is_target_copy(target)
                && replacements
                    .iter()
                    .any(|replaced| replaced.target == *target)
        };
        let replaced = overrides
            .iter()
            .filter(move |(_, found)| is_replaced(found));
        replaced.map(|(name, _)| name.clone()).collect::<Vec<_>>()
    };
    let imported_by = |body: &Expr| {
        let found = RefCell::new(BTreeSet::new());
        crate::eval::visit_subexpressions(body, &|part| {
            let used = crate::eval::names_of(part).iter();
            let names = used.flat_map(|name| match is_imported(name) {
                true => vec![name.clone()],
                false => replaced_by(name),
            });
            found.borrow_mut().extend(names);
            false
        });
        found.into_inner()
    };
    let users: Vec<(bool, &Expr, BTreeSet<Arc<str>>)> = definitions
        .values()
        .map(|(params, body)| (params.is_empty(), body.as_ref(), imported_by(body)))
        .filter(|(_, _, imported)| !imported.is_empty())
        .collect();
    if users.is_empty() {
        return BTreeSet::new();
    }
    let all_vars: Vec<Arc<str>> = vars.iter().chain(&declarations.vars).cloned().collect();
    let mut all = declarations.definitions.clone();
    all.extend(
        definitions
            .iter()
            .map(|(name, d)| (name.clone(), d.clone())),
    );
    let candidates: Vec<_> = users
        .into_iter()
        .filter(|(_, body, _)| {
            !crate::eval::references_state_through(body, &all_vars, &all, &|_| false)
        })
        .collect();
    let is_named = candidates.iter().any(|(is_plain, body, _)| {
        let is_branching =
            |name: &Arc<str>| is_imported(name) || crate::config::is_target_copy(name);
        *is_plain && parser::can_branch(body, &is_branching)
    });
    if !is_named {
        return BTreeSet::new();
    }
    let uses_replacement = |body: &Expr| {
        crate::eval::refers_through_definitions(body, &all, &|part| {
            let mut used = crate::eval::names_of(part).iter();
            used.any(|name| crate::config::is_target_copy(name))
        })
    };
    candidates
        .into_iter()
        .flat_map(|(_, _, imported)| imported)
        .map(|name| match declarations.definitions.get(&name) {
            _ if overrides.contains_key(&name) => crate::ast::imported_candidate_key(&name),
            Some((_, body))
                if uses_replacement(body)
                    || crate::eval::references_state(body, &all_vars, &all) =>
            {
                crate::ast::imported_candidate_key(&name)
            }
            _ => crate::ast::imported_constant_key(&name),
        })
        .collect()
}

/// The names that are built in unless a module gives them another meaning: the infix symbols,
/// by their [`infix_key`], and the operators of the standard modules.
fn redefinable_names() -> impl Iterator<Item = Arc<str>> {
    let symbols = parser::REDEFINABLE_INFIX_SYMBOLS.iter();
    symbols
        .map(|symbol| infix_key(symbol))
        .chain(parser::standard_names().map(crate::intern::intern))
}

/// Where a definition of one of the [`redefinable_names`] is written.
#[derive(Clone, Copy, PartialEq)]
enum SymbolSource {
    Standard,
    Specification,
}

/// Where the definition of `name` among the `symbols` that a module imports is written.
fn source_among(
    symbols: &BTreeMap<Arc<str>, (SymbolSource, bool)>,
    name: &Arc<str>,
) -> Option<SymbolSource> {
    symbols.get(name).map(|(source, _)| *source)
}

/// The [`redefinable_names`] that a module shows, each with the first definition of it.
type ShownSymbols = BTreeMap<Arc<str>, SymbolSource>;

/// The [`redefinable_names`] that the standard module `module` shows.
fn standard_symbols(module: &str) -> ShownSymbols {
    let is_infix = |key: &Arc<str>| {
        let mut operators = STANDARD_INFIX_OPERATORS.iter();
        operators.any(|(writer, symbol, _)| {
            infix_symbol(key) == Some(*symbol) && crate::stdlib::gives(module, writer, key)
        })
    };
    redefinable_names()
        .filter(|key| {
            crate::stdlib::definition_seen_through(module, key).is_some() || is_infix(key)
        })
        .map(|key| (key, SymbolSource::Standard))
        .collect()
}

/// The [`crate::ast::replaced_module_key`] of each standard module that a module with these
/// imports names and that a file takes the place of.
fn replaced_modules(
    extends: &[Arc<str>],
    around: Option<&crate::ast::NestedScope>,
    instances: &[InstanceDecl],
    registry: &ModuleRegistry,
    spec_path: &Path,
) -> BTreeSet<Arc<str>> {
    let extended_around = around.map_or(&[][..], |scope| &scope.extends);
    let instances_around = around.map_or(&[][..], |scope| &scope.instances);
    extends
        .iter()
        .chain(extended_around)
        .chain(
            instances
                .iter()
                .chain(instances_around)
                .map(|inst| &inst.module_name),
        )
        .filter(|name| crate::stdlib::is_stdlib_module(name))
        .filter(|name| !registry.is_standard(name, spec_path))
        .map(|name| crate::ast::replaced_module_key(name))
        .collect()
}

/// The [`redefinable_names`] that a module with these imports does not use as built in: the
/// ones whose first definition among what it imports is not that of a standard module, and
/// those that are constants or variables of what it extends, or of what the modules `around` it
/// extend unless it imports the standard one itself. An `INSTANCE` shows neither. With them, its
/// [`replaced_modules`].
fn inherited_infix_symbols(
    extends: &[Arc<str>],
    around: Option<&crate::ast::NestedScope>,
    instances: &[InstanceDecl],
    registry: &mut ModuleRegistry,
    spec_path: &Path,
) -> BTreeSet<Arc<str>> {
    let extended = registry.imported_symbols(extends, None, &[], spec_path);
    let constants_around = around.map_or_else(BTreeSet::new, |scope| {
        extended_infix_constants(&scope.extends, registry, spec_path)
    });
    registry
        .imported_symbols(extends, around, instances, spec_path)
        .into_iter()
        .filter(|(_, (source, _))| *source == SymbolSource::Specification)
        .map(|(key, _)| key)
        .chain(
            constants_around
                .into_iter()
                .filter(|key| !extended.contains_key(key)),
        )
        .chain(extended_infix_constants(extends, registry, spec_path))
        .chain(replaced_modules(
            extends, around, instances, registry, spec_path,
        ))
        .collect()
}

/// The [`redefinable_names`] that are constants or variables declared in the modules `extends` or in those
/// that they extend.
fn extended_infix_constants(
    extends: &[Arc<str>],
    registry: &mut ModuleRegistry,
    spec_path: &Path,
) -> BTreeSet<Arc<str>> {
    let mut constants = BTreeSet::new();
    let mut pending = extends.to_vec();
    let mut seen = BTreeSet::new();
    while let Some(name) = pending.pop() {
        if registry.is_standard(&name, spec_path) || !seen.insert(name.clone()) {
            continue;
        }
        let Ok(module) = registry.load(&name, spec_path) else {
            continue;
        };
        let captured = captured_names(module);
        constants.extend(
            redefinable_names()
                .filter(|key| module.constants.contains(key) || module.vars.contains(key))
                .filter(|key| !captured.contains(key)),
        );
        pending.extend(module.extends.iter().cloned());
    }
    constants
}

/// What a named instance `I` of a module shows besides the definitions of the
/// module and of what it imports.
#[derive(Debug, Clone, Default)]
pub struct InstanceInterface {
    /// The standard modules the module extends or instances without a name and
    /// not `LOCAL`, directly or through the modules it so imports: `I!+` is the
    /// `+` of Naturals when it is among them and the module does not define `+`.
    pub standard_modules: BTreeSet<Arc<str>>,
}

/// The [`InstanceInterface`] of each module that `instances` name, by module.
pub type InstanceInterfaces = BTreeMap<Arc<str>, InstanceInterface>;

/// The standard modules that importing `modules` (by `EXTENDS` or an unnamed
/// `INSTANCE`) makes visible.
fn exported_standard_modules(
    modules: &[Arc<str>],
    resolver: &mut InstanceResolver,
    seen: &mut Vec<Arc<str>>,
) -> BTreeSet<Arc<str>> {
    let mut exported = BTreeSet::new();
    for name in modules {
        if seen.contains(name) {
            continue;
        }
        seen.push(name.clone());
        if resolver.registry.is_standard(name, &resolver.spec_path) {
            exported.insert(name.clone());
            if name.as_ref() == "Integers" {
                exported.insert("Naturals".into());
            }
            continue;
        }
        let Ok(module) = resolver.registry.load(name, &resolver.spec_path) else {
            continue;
        };
        let unnamed = module
            .instances
            .iter()
            .filter(|inst| inst.alias.is_none() && !inst.local)
            .map(|inst| inst.module_name.clone());
        let public: Vec<Arc<str>> = module.extends.iter().cloned().chain(unnamed).collect();
        exported.extend(exported_standard_modules(&public, resolver, seen));
    }
    exported
}

/// The [`InstanceInterface`] of the module of each named instance among
/// `instances`, loading the modules next to `spec_path`.
pub fn instance_interfaces(
    instances: &[InstanceDecl],
    spec_path: &Path,
    overrides: &parser::OperatorOverrides,
) -> InstanceInterfaces {
    let mut resolver =
        InstanceResolver::new(spec_path, ModuleRegistry::with_overrides(overrides.clone()));
    let mut interfaces = InstanceInterfaces::new();
    for inst in instances.iter().filter(|inst| inst.alias.is_some()) {
        if !interfaces.contains_key(&inst.module_name) {
            let module = std::slice::from_ref(&inst.module_name);
            let interface = InstanceInterface {
                standard_modules: exported_standard_modules(module, &mut resolver, &mut Vec::new()),
            };
            interfaces.insert(inst.module_name.clone(), interface);
        }
    }
    interfaces
}

/// The standard modules with a definition that TLC does not take for a constant.
const VARYING_STANDARD_MODULES: [&str; 4] = ["TLC", "FiniteSets", "Bags", "Toolbox"];

/// Those of `instances`, all of the run, that a `LET` declares and whose module shows a
/// definition that TLC does not take for a constant, itself, through what it imports or through
/// its named instances. `resolution` has the definitions of each, with its substitutions applied
/// if it has no parameters.
pub(crate) fn varying_let_instances(
    instances: &[InstanceDecl],
    resolution: &InstanceResolution,
    spec: &Spec,
    spec_path: &Path,
) -> BTreeSet<Arc<str>> {
    let is_of_let = |alias: &Arc<str>| {
        let written = alias.rsplit('!').next().unwrap_or(alias);
        crate::ast::is_let_instance_alias(written)
    };
    let declared: Vec<(&Arc<str>, &Arc<str>)> = instances
        .iter()
        .filter_map(|inst| Some((inst.alias.as_ref()?, &inst.module_name)))
        .filter(|(alias, _)| is_of_let(alias))
        .collect();
    if declared.is_empty() || !spec.infix_symbols.contains(crate::ast::SIDE_EFFECT_KEY) {
        return BTreeSet::new();
    }
    let mut resolver = InstanceResolver::new(spec_path, ModuleRegistry::for_spec(spec));
    declared
        .into_iter()
        .filter(|(alias, module)| {
            shows_varying_definition(alias, module, (spec, resolution), &mut resolver)
        })
        .map(|(alias, _)| alias.clone())
        .collect()
}

fn shows_varying_definition(
    alias: &Arc<str>,
    module: &Arc<str>,
    (spec, resolution): (&Spec, &InstanceResolution),
    resolver: &mut InstanceResolver,
) -> bool {
    let imported =
        exported_standard_modules(std::slice::from_ref(module), resolver, &mut Vec::new());
    if imported
        .iter()
        .any(|name| VARYING_STANDARD_MODULES.contains(&crate::stdlib::base_module(name)))
    {
        return true;
    }
    let shown = resolver
        .registry
        .exported_names(module, &resolver.spec_path.clone());
    let theorems = resolver
        .registry
        .get(module)
        .map_or_else(BTreeSet::new, |module| module.theorem_names.clone());
    let (resolved, parameterized, _) = resolution;
    let template = || {
        parameterized
            .get(alias)
            .map(|instance| &instance.module_defs)
    };
    let varies = resolved
        .get(alias)
        .or_else(template)
        .is_some_and(|definitions| {
            shown.definitions.difference(&theorems).any(|name| {
                let key = instance_key(alias, name);
                let definition = definitions.get(name).or_else(|| definitions.get(&key));
                definition.is_some_and(|(_, body)| {
                    crate::eval::is_above_constant_level(body, &spec.vars, definitions)
                })
            })
        });
    varies
        || shown.instances.iter().any(|inst| {
            inst.alias.as_ref().is_some_and(|inner| {
                let nested = nested_alias(alias, inner);
                shows_varying_definition(&nested, &inst.module_name, (spec, resolution), resolver)
            })
        })
}

fn collect_declarations(
    name: &Arc<str>,
    resolver: &mut InstanceResolver,
    visited: &mut Vec<Arc<str>>,
    declarations: &mut Declarations,
) -> Result<(), String> {
    if visited.contains(name) {
        return Ok(());
    }
    visited.push(name.clone());
    if resolver.registry.is_standard(name, &resolver.spec_path) {
        return Ok(());
    }
    let module = match resolver.registry.load(name, &resolver.spec_path) {
        Ok(module) => module,
        Err(error @ ModuleError::ParseError(_)) => return Err(error.describe(name)),
        Err(_) => return Ok(()),
    };
    let captured = captured_names(module);
    let declared = |names: &[Arc<str>]| -> Vec<Arc<str>> {
        names
            .iter()
            .filter(|name| !captured.contains(*name))
            .cloned()
            .collect()
    };
    let (vars, constants) = (declared(&module.vars), declared(&module.constants));
    let around = module.nested.clone();
    let (extends, instances, theorem_names, infix_symbols) = (
        module.extends.clone(),
        module.instances.clone(),
        module.theorem_names.clone(),
        module.infix_symbols.clone(),
    );
    let assume_sites = module.assume_sites.clone();
    let written = (module.definitions.clone(), module.assumes.clone());
    let local_names = LocalNames::of(name, module, &declarations.conflicts);
    let operator_arities = local_names.keyed(module.operator_arities.clone());
    let written_conjuncts = module.written_conjuncts.clone();
    let constant_operators = module.constant_operators.clone();
    for inner in &extends {
        collect_declarations(inner, resolver, visited, declarations)?;
    }
    let has_side_effect = infix_symbols.contains(crate::ast::SIDE_EFFECT_KEY);
    let chooses_at_random = resolver.registry.has_random_choice();
    let inherited: BTreeSet<Arc<str>> = inherited_infix_symbols(
        &extends,
        around.as_deref(),
        &instances,
        &mut resolver.registry,
        &resolver.spec_path,
    )
    .into_iter()
    .chain(match (has_side_effect, chooses_at_random) {
        (false, false) => BTreeSet::new(),
        _ => {
            let importer = Importer {
                name,
                instances: &instances,
                vars: &vars
                    .iter()
                    .chain(&declarations.vars)
                    .cloned()
                    .collect::<Vec<_>>(),
                captured: &captured,
                scopes: &declarations.scopes,
                own: &[],
                is_seen: &|name| written.0.contains_key(name),
                conflicts: &declarations.conflicts,
                merged: true,
            };
            let mut seen = Declarations {
                vars: declarations.vars.clone(),
                constants: declarations.constants.clone(),
                definitions: declarations.definitions.clone(),
                ..Declarations::default()
            };
            if let Ok(imports) = resolver.imports(&importer, &mut Vec::new()) {
                seen.import(&imports, imports.links.iter());
            }
            let mut keys = random_constants(&written.0, &vars, &seen, chooses_at_random);
            if has_side_effect {
                let overrides = &resolver.registry.overrides;
                keys.extend(imported_constants(&written.0, &vars, &seen, overrides));
            }
            keys
        }
    })
    .filter(|symbol| !infix_symbols.contains(symbol))
    .collect();
    let (definitions, assumes, instances, written_conjuncts) = match inherited.is_empty() {
        true => (written.0, written.1, instances, written_conjuncts),
        false => {
            let reparsed = resolver.registry.reparse_with_infix_symbols(
                name,
                &resolver.spec_path,
                inherited,
            )?;
            (
                reparsed.definitions.clone(),
                reparsed.assumes.clone(),
                reparsed.instances.clone(),
                reparsed.written_conjuncts.clone(),
            )
        }
    };
    let written_conjuncts = local_names.keyed(written_conjuncts);
    let instances: Vec<InstanceDecl> = resolver
        .giving_standard_operators(name, instances)
        .into_iter()
        .map(|inst| InstanceDecl {
            alias: inst
                .alias
                .map(|alias| LocalNames::key(&local_names.instances, &alias)),
            ..inst
        })
        .collect();
    let scope_vars: Vec<Arc<str>> = vars.iter().chain(&declarations.vars).cloned().collect();
    let declared = resolver.declared_with_extends(name, declared_names, &mut Vec::new());
    let own: Vec<(Arc<str>, Expr)> = local_names
        .definitions
        .iter()
        .map(Link::renaming)
        .filter(|(name, _)| !declared.contains(name))
        .chain(resolver.link_paths(local_names.instances.iter(), &instances, |key| key.clone()))
        .collect();
    let is_own = |name: &Arc<str>| {
        definitions.contains_key(name)
            || declared.contains(name)
            || local_names.instances.iter().any(|link| link.name == *name)
    };
    let extended = declarations.seen_through(&extends, is_own);
    let is_definition = |link: &&Link| declarations.definitions.contains_key(&link.key);
    let own: Vec<(Arc<str>, Expr)> = own
        .into_iter()
        .chain(extended.iter().filter(is_definition).map(Link::renaming))
        .chain(resolver.link_paths(extended.iter(), &declarations.instances, |key| key.clone()))
        .collect();
    let is_seen = |name: &Arc<str>| {
        is_own(name)
            || declares_instance(&instances, name)
            || extended.iter().any(|link| link.name == *name)
    };
    let importer = Importer {
        name,
        instances: &instances,
        vars: &scope_vars,
        captured: &captured,
        scopes: &declarations.scopes,
        own: &own,
        is_seen: &is_seen,
        conflicts: &declarations.conflicts,
        merged: true,
    };
    let imports = resolver.imports(&importer, &mut Vec::new())?;
    resolver.reject_early_uses_in(name, &imports.links)?;
    let is_kept = |link: &&Link| link.local || declarations.conflicts.contains(&link.name);
    let kept_links = first_links(imports.links.iter().filter(is_kept), is_seen);
    let local_links = || kept_links.iter();
    let around: Vec<(Arc<str>, Expr)> = own
        .into_iter()
        .chain(scope_around(&declarations.scopes, name))
        .collect();
    let local_paths = resolver.link_paths(local_links(), &imports.instances, |key| key.clone());
    let imported = [
        around.clone(),
        imported_definitions(&imports, imports.links.iter(), &definitions),
        local_paths.clone(),
    ]
    .concat();
    let hidden = [around, renamings(&definitions, local_links()), local_paths].concat();
    for inst in instances.iter().filter(|inst| inst.alias.is_some()) {
        declarations
            .instances
            .retain(|earlier| earlier.alias != inst.alias);
        declarations.instances.push(resolver.in_scope(
            name,
            inst,
            &imported,
            &hidden,
            &declarations.scopes,
        ));
    }
    let own_links = local_names.definitions.iter().chain(&local_names.instances);
    let shown = own_links.chain(&extended).chain(&kept_links);
    let is_shown = |link: &&Link| !link.local && declarations.conflicts.contains(&link.name);
    let mut shown: Vec<Link> = shown.filter(is_shown).cloned().collect();
    shown.retain(|link| {
        let spec_path = &resolver.spec_path;
        resolver.registry.can_show(name, &link.name, spec_path)
    });
    declarations.shown.insert(name.clone(), shown);
    let conflicts = declarations.conflicts.clone();
    let is_plain = |link: &&Link| !link.local && !conflicts.contains(&link.name);
    declarations.import(&imports, imports.links.iter().filter(is_plain));
    declarations.add(
        &vars,
        &constants,
        &constant_operators,
        &local_names.keyed(substitute_definitions(&definitions, &hidden)),
        &operator_arities,
        &written_conjuncts,
    );
    declarations.assumes.extend(
        assumes
            .iter()
            .map(|assume| substitute_expr(assume, &hidden)),
    );
    declarations.assume_sites.extend(assume_sites);
    let is_plain = |name: &Arc<str>| !conflicts.contains(name);
    declarations
        .theorem_names
        .extend(theorem_names.into_iter().filter(is_plain));
    let meanings = resolver.meanings_around(name, &hidden);
    declarations
        .scopes
        .insert(name.clone(), [hidden, meanings].concat());
    Ok(())
}

/// A name a module sees, through an unnamed `INSTANCE` or as a definition of its
/// own that is kept under a key, and the key of the definition it stands for.
#[derive(Clone)]
struct Link {
    name: Arc<str>,
    key: Arc<str>,
    local: bool,
    theorem: bool,
    /// The module of the `INSTANCE` that brings the name in, and where it is
    /// written.
    origin: (Arc<str>, (usize, usize)),
}

impl Link {
    /// What replaces the uses of the name.
    fn renaming(&self) -> (Arc<str>, Expr) {
        (self.name.clone(), Expr::Var(self.key.clone()))
    }
}

/// The definitions and named instances that a module declares `LOCAL`, or that are among the
/// [`Declarations::conflicts`], which [`collect_declarations`] keeps under keys
/// ([`crate::ast::local_key`]).
struct LocalNames {
    definitions: Vec<Link>,
    instances: Vec<Link>,
}

impl LocalNames {
    fn of(name: &Arc<str>, module: &Spec, conflicts: &BTreeSet<Arc<str>>) -> Self {
        let link = |local: &Arc<str>, is_local: bool| Link {
            name: local.clone(),
            key: crate::ast::local_key(local, name),
            local: is_local,
            theorem: module.theorem_names.contains(local),
            origin: (name.clone(), (0, 0)),
        };
        let definitions = module
            .definitions
            .keys()
            .map(|op| (op, module.defines_local(op)))
            .filter(|(op, is_local)| *is_local || conflicts.contains(*op))
            .map(|(op, is_local)| link(op, is_local))
            .collect();
        let instances = module
            .instances
            .iter()
            .filter_map(|inst| Some((inst.alias.as_ref()?, inst.local)))
            .filter(|(alias, is_local)| *is_local || conflicts.contains(*alias))
            .map(|(alias, is_local)| link(alias, is_local))
            .collect();
        Self {
            definitions,
            instances,
        }
    }

    /// The key of `name` when it is one of `links`, or else `name`.
    fn key(links: &[Link], name: &Arc<str>) -> Arc<str> {
        let local = links.iter().find(|link| link.name == *name);
        local.map_or(name, |link| &link.key).clone()
    }

    /// `map`, about the definitions of the module, with the `LOCAL` ones under
    /// their keys.
    fn keyed<T>(&self, map: BTreeMap<Arc<str>, T>) -> BTreeMap<Arc<str>, T> {
        if self.definitions.is_empty() {
            return map;
        }
        map.into_iter()
            .map(|(name, value)| (Self::key(&self.definitions, &name), value))
            .collect()
    }
}

/// A part of a module that uses a name, and where it is written.
struct NameUser {
    what: String,
    site: (usize, usize),
}

/// The first use in `module`, or in a module nested in it, of the name of one of
/// `links` that is written before the `INSTANCE` the link comes from, where the
/// name is not defined or declared by the module that uses it.
fn early_use<'a>(
    module: &Spec,
    links: &BTreeMap<&Arc<str>, &'a Link>,
) -> Option<(NameUser, &'a Link)> {
    let nested = module
        .nested_modules
        .values()
        .filter_map(|nested| early_use(nested, links));
    early_use_in(module, links)
        .into_iter()
        .chain(nested)
        .min_by_key(|(user, _)| user.site)
}

/// [`early_use`] in `module` itself.
fn early_use_in<'a>(
    module: &Spec,
    links: &BTreeMap<&Arc<str>, &'a Link>,
) -> Option<(NameUser, &'a Link)> {
    let visible: Vec<&Link> = links
        .values()
        .copied()
        .filter(|link| {
            !module.definition_sites.contains_key(&link.name)
                && !module.vars.contains(&link.name)
                && !module.constants.contains(&link.name)
                && !declares_instance(&module.instances, &link.name)
        })
        .collect();
    let markers: Vec<(Arc<str>, Expr)> = visible.iter().map(|link| link.renaming()).collect();
    let last = visible.iter().map(|link| link.origin.1).max();
    let used = |expr: &Expr, params: &[Arc<str>], site: (usize, usize)| {
        if last.is_none_or(|last| site >= last) || substitute_expr(expr, &markers) == *expr {
            return None;
        }
        let later: Vec<&Link> = visible
            .iter()
            .filter(|link| site < link.origin.1 && !params.contains(&link.name))
            .copied()
            .collect();
        let refers = |markers: &[(Arc<str>, Expr)]| substitute_expr(expr, markers) != *expr;
        let all: Vec<(Arc<str>, Expr)> = later.iter().map(|link| link.renaming()).collect();
        (!all.is_empty() && refers(&all))
            .then(|| later.into_iter().find(|link| refers(&[link.renaming()])))
            .flatten()
    };
    let in_definitions = module.definition_sites.iter().filter_map(|(name, site)| {
        let (params, body) = module.definitions.get(name)?;
        let link = used(body, params, *site)?;
        let what = format!("the definition of `{}`", name_shown(name));
        Some((NameUser { what, site: *site }, link))
    });
    let in_assumes =
        module
            .assumes
            .iter()
            .zip(&module.assume_sites)
            .filter_map(|(assume, written)| {
                let site = (written.line, written.column);
                let what = "an ASSUME".to_string();
                Some((NameUser { what, site }, used(assume, &[], site)?))
            });
    let in_instances = module.instances.iter().filter_map(|inst| {
        let bound = module.written_names.bound.get(&inst.site);
        let bound: Vec<Arc<str>> = inst
            .params
            .iter()
            .chain(bound.into_iter().flatten())
            .cloned()
            .collect();
        let link = inst
            .substitutions
            .iter()
            .find_map(|(_, expr)| used(expr, &bound, inst.site))?;
        let what = format!("an INSTANCE of {}", inst.module_name);
        Some((
            NameUser {
                what,
                site: inst.site,
            },
            link,
        ))
    });
    in_definitions
        .chain(in_assumes)
        .chain(in_instances)
        .min_by_key(|(user, _)| user.site)
}

/// An expression that a module writes, the names bound around it and the line and column it is
/// at.
struct WrittenExpr<'a> {
    expr: &'a Expr,
    bound: Vec<Arc<str>>,
    site: (usize, usize),
    /// The name it is given to and cannot use: a function can use its own.
    defines: Option<&'a Arc<str>>,
}

/// The bodies of the definitions and named theorems that `module` writes, its assumptions and what its instances
/// substitute.
fn written_exprs(module: &Spec) -> Vec<WrittenExpr<'_>> {
    let sites = module.definition_sites.iter();
    let named = sites.chain(&module.written_names.theorems);
    let definitions = named.filter_map(|(name, site)| {
        let (params, body) = module.definitions.get(name)?;
        Some(WrittenExpr {
            expr: body,
            bound: params.clone(),
            site: *site,
            defines: Some(name).filter(|name| !module.written_names.functions.contains(*name)),
        })
    });
    let assumptions = module
        .assumes
        .iter()
        .zip(&module.assume_sites)
        .map(|(assume, written)| WrittenExpr {
            expr: assume,
            bound: Vec::new(),
            site: (written.line, written.column),
            defines: None,
        });
    let counted = module.instances.iter().filter(|inst| inst.is_written());
    let repeated = module.written_names.repeated.iter();
    let given = counted
        .map(|inst| (inst, inst.alias.as_ref()))
        .chain(repeated.map(|inst| (inst, None)))
        .flat_map(|(inst, defines)| {
            let around = module.written_names.bound.get(&inst.site);
            let bound = around.into_iter().flatten().chain(&inst.params);
            let bound: Vec<Arc<str>> = bound.cloned().collect();
            inst.substitutions.iter().map(move |(_, expr)| WrittenExpr {
                expr,
                bound: bound.clone(),
                site: inst.site,
                defines,
            })
        });
    definitions.chain(assumptions).chain(given).collect()
}

/// Where `module` first defines or declares each name of its own.
fn own_sites(module: &Spec) -> BTreeMap<&Arc<str>, (usize, usize)> {
    let instances = module.instances.iter().filter(|inst| inst.is_written());
    let named = instances.filter_map(|inst| Some((inst.alias.as_ref()?, inst.site)));
    let mut sites = BTreeMap::new();
    let definitions = module.definition_sites.iter();
    let written = &module.written_names;
    for (name, site) in definitions
        .chain(&written.declarations)
        .chain(&written.theorems)
        .map(|(name, site)| (name, *site))
        .chain(named)
    {
        let first = sites.entry(name).or_insert(site);
        *first = site.min(*first);
    }
    sites
}

/// What a module's unnamed `INSTANCE`s bring in: the names it sees, and the
/// definitions behind them under their keys.
#[derive(Default)]
struct Imports {
    links: Vec<Link>,
    scoped: DefinitionMap,
    instances: Vec<InstanceDecl>,
    scopes: Scopes,
}

/// A module whose unnamed instances are imported.
struct Importer<'a> {
    name: &'a str,
    instances: &'a [InstanceDecl],
    /// Its variables, with those of the modules it extends.
    vars: &'a [Arc<str>],
    /// The names it sees of the modules around it.
    captured: &'a BTreeSet<Arc<str>>,
    /// The scopes of the modules it extends.
    scopes: &'a Scopes,
    /// What replaces its own names that the modules it instances see, nested in it or
    /// by an implicit substitution, and the root does not see under the same name.
    own: &'a [(Arc<str>, Expr)],
    /// Whether the module has a name by itself or from what it extends, which come before
    /// what its instances bring in.
    is_seen: &'a dyn Fn(&Arc<str>) -> bool,
    /// The [`Declarations::conflicts`]: such a name is replaced by the key of what the module
    /// sees, also when the root sees another.
    conflicts: &'a BTreeSet<Arc<str>>,
    /// Whether its definitions are merged into those of the root, under their
    /// names, and not copied under keys.
    merged: bool,
}

/// The names that `module` sees of the modules around it.
fn captured_names(module: &Spec) -> BTreeSet<Arc<str>> {
    let scope = module.nested.as_ref();
    scope
        .map(|scope| scope.captured.clone())
        .unwrap_or_default()
}

struct InstanceResolver {
    registry: ModuleRegistry,
    spec_path: PathBuf,
    deferred_modules: Vec<Arc<str>>,
    /// The [`MergeOf`] this resolver is for, and how many copies of modules it has made.
    merge: Arc<str>,
    is_root: bool,
    copies: usize,
}

impl InstanceResolver {
    fn new(spec_path: &Path, registry: ModuleRegistry) -> Self {
        Self::merging(MergeOf::Root, spec_path, registry)
    }

    fn merging(merge: MergeOf, spec_path: &Path, registry: ModuleRegistry) -> Self {
        Self {
            registry,
            spec_path: spec_path.to_path_buf(),
            deferred_modules: Vec::new(),
            merge: merge.mark(),
            is_root: matches!(merge, MergeOf::Root | MergeOf::WrittenRoot),
            copies: 0,
        }
    }

    /// What tells the next copy of a module from the others. A merge that is repeated gives
    /// its copies the same names, so a definition kept from one still finds what it uses in
    /// another.
    fn next_copy(&mut self) -> String {
        let copy = format!("{}{}", self.copies, self.merge);
        self.copies += 1;
        copy
    }

    fn defer(&mut self, module: &Arc<str>) {
        if !self.deferred_modules.contains(module) {
            self.deferred_modules.push(module.clone());
        }
    }

    /// The names that `root` and the modules it extends, directly or through others, get from
    /// more than one module: by a definition or named instance that an extended module writes,
    /// or by an unnamed `INSTANCE`. Leaves out a definition that a module extends and writes
    /// too, which SANY refuses: here its own takes the place of the other. A named instance is
    /// no such definition, so each of two of one name stays the one of its module.
    ///
    /// An `INSTANCE` of a module with constants or variables makes definitions of its own.
    fn conflicts(&mut self, root: &Spec) -> BTreeSet<Arc<str>> {
        let mut providers: BTreeMap<Arc<str>, BTreeSet<Arc<str>>> = BTreeMap::new();
        let mut redefined = BTreeSet::new();
        let mut visited: Vec<Arc<str>> = Vec::new();
        let mut pending: Vec<Option<Arc<str>>> = vec![None];
        while let Some(module) = pending.pop() {
            let loaded = match &module {
                None => root,
                Some(name)
                    if visited.contains(name)
                        || self.registry.is_standard(name, &self.spec_path) =>
                {
                    continue;
                }
                Some(name) => match self.registry.load(name, &self.spec_path) {
                    Ok(loaded) => loaded,
                    Err(_) => continue,
                },
            };
            let (extends, instances) = (loaded.extends.clone(), loaded.instances.clone());
            let own: Vec<Arc<str>> = (loaded.definitions.keys())
                .filter(|name| !loaded.defines_local(name))
                .cloned()
                .collect();
            let aliases = (loaded.instances.iter())
                .filter(|inst| !inst.local)
                .filter_map(|inst| inst.alias.clone());
            let provider = module.clone().unwrap_or_default();
            for alias in aliases {
                providers.entry(alias).or_default().insert(provider.clone());
            }
            if let Some(name) = &module {
                let extended = self.registry.imported_names(&extends, &[], &self.spec_path);
                redefined.extend(own.iter().filter(|own| extended.contains(own)).cloned());
                for own in own {
                    providers.entry(own).or_default().insert(name.clone());
                }
                visited.push(name.clone());
            }
            for inst in instances.iter().filter(|inst| inst.alias.is_none()) {
                let shown = self
                    .registry
                    .exported_names(&inst.module_name, &self.spec_path);
                let aliases = shown
                    .instances
                    .iter()
                    .filter_map(|inst| inst.alias.as_ref());
                for name in shown.definitions.iter().chain(aliases) {
                    let found = self.provided_by_instance(name, inst, &provider, &mut Vec::new());
                    providers.entry(name.clone()).or_default().extend(found);
                }
            }
            pending.extend(extends.into_iter().map(Some));
        }
        let conflicts = providers.into_iter().filter(|(_, found)| found.len() > 1);
        conflicts
            .map(|(name, _)| name)
            .filter(|name| !redefined.contains(name))
            .collect()
    }

    /// What tells the definition or named instance `name` that `module` shows from others of
    /// that name: the module that writes it, and each `INSTANCE` on the way that makes
    /// definitions of its own. `None` when `module` has the name only as a `LOCAL` one.
    fn provider(
        &mut self,
        name: &Arc<str>,
        module: &Arc<str>,
        visiting: &mut Vec<Arc<str>>,
    ) -> Option<Arc<str>> {
        if visiting.contains(module)
            || self.registry.is_standard(module, &self.spec_path)
            || !self.registry.can_show(module, name, &self.spec_path)
        {
            return None;
        }
        let loaded = self.registry.load(module, &self.spec_path).ok()?;
        if loaded.local_names().contains(name) {
            return None;
        }
        if loaded.definitions.contains_key(name) || declares_instance(&loaded.instances, name) {
            return Some(module.clone());
        }
        let (extends, instances) = (loaded.extends.clone(), loaded.instances.clone());
        visiting.push(module.clone());
        let extended = (extends.iter()).find_map(|used| self.provider(name, used, visiting));
        let found = extended.or_else(|| {
            let mut unnamed = instances.iter().filter(|inst| inst.alias.is_none());
            unnamed
                .find_map(|inst| {
                    let found = self.provided_by_instance(name, inst, module, visiting)?;
                    Some((!inst.local).then_some(found))
                })
                .flatten()
        });
        visiting.pop();
        found
    }

    /// [`Self::provider`] for what the unnamed instance `inst` in `module` brings in.
    fn provided_by_instance(
        &mut self,
        name: &Arc<str>,
        inst: &InstanceDecl,
        module: &Arc<str>,
        visiting: &mut Vec<Arc<str>>,
    ) -> Option<Arc<str>> {
        let provider = self.provider(name, &inst.module_name, visiting)?;
        let declared = self
            .registry
            .declared_names(&inst.module_name, &self.spec_path);
        match declared.constants.is_empty() && declared.variables.is_empty() {
            true => Some(provider),
            false => Some(format!("{provider} {:?} {module}", inst.site).into()),
        }
    }

    /// What the unnamed instances of `importer` bring in.
    fn imports(
        &mut self,
        importer: &Importer,
        loading: &mut Vec<Arc<str>>,
    ) -> Result<Imports, String> {
        let mut imports = Imports::default();
        for inst in importer
            .instances
            .iter()
            .filter(|inst| inst.alias.is_none())
        {
            if self
                .registry
                .is_standard(&inst.module_name, &self.spec_path)
            {
                self.defer(&inst.module_name);
                continue;
            }
            let local: Vec<(Arc<str>, Expr)> = importer
                .own
                .iter()
                .cloned()
                .chain(
                    imports
                        .links
                        .iter()
                        .filter(|link| {
                            importer.merged
                                && (link.local || importer.conflicts.contains(&link.name))
                                && !(importer.is_seen)(&link.name)
                        })
                        .filter(|link| imports.scoped.contains_key(&link.key))
                        .map(Link::renaming),
                )
                .collect();
            let written = rename_substitutions(inst, &local);
            let earlier: Vec<(Arc<str>, Expr)> = scope_around(importer.scopes, &inst.module_name)
                .into_iter()
                .chain(local)
                .collect();
            let mut substitutions: Vec<(Arc<str>, Expr)> = written
                .into_iter()
                .chain(self.implicit_imports(importer.name, inst, &earlier))
                .collect();
            if !substitutions.is_empty() {
                let site = format!("{} {:?}", importer.name, inst.site);
                let place = Expr::TupleLit(vec![
                    Expr::Lit(crate::ast::Value::Str(site.into())),
                    Expr::Var(crate::ast::INSTANCE_NAME.into()),
                ]);
                substitutions.push((crate::ast::INSTANCE_NAME.into(), place));
            }
            let Some(instance) = self.instantiate(
                &inst.module_name,
                &substitutions,
                Some(importer.vars),
                loading,
            )?
            else {
                continue;
            };
            imports.scoped.extend(instance.scoped);
            imports.instances.extend(instance.instances);
            let seen = instance
                .links
                .into_iter()
                .filter(|link| !importer.captured.contains(&link.name));
            imports.links.extend(seen.map(|link| Link {
                local: inst.local,
                origin: (inst.module_name.clone(), inst.site),
                ..link
            }));
        }
        Ok(imports)
    }

    /// The constants and variables that each of `instances` has to substitute and leaves out,
    /// of those with the name of an infix operator or of a standard one.
    fn omitted_operators(&mut self, instances: &[InstanceDecl]) -> Vec<Vec<Arc<str>>> {
        instances
            .iter()
            .map(|inst| {
                let declared = self
                    .registry
                    .declared_names(&inst.module_name, &self.spec_path);
                let is_given = |name: &Arc<str>| {
                    inst.params.contains(name)
                        || inst.substitutions.iter().any(|(target, _)| target == name)
                };
                declared
                    .constants
                    .iter()
                    .chain(&declared.variables)
                    .filter(|name| {
                        let is_redefinable = infix_symbol(name).is_some()
                            || crate::lexer::builtin_operator_arity(name).is_some();
                        is_redefinable && !is_given(name)
                    })
                    .cloned()
                    .collect()
            })
            .collect()
    }

    /// The `instances` of the loaded module `writer`, each [`with_standard_operators`].
    fn giving_standard_operators(
        &mut self,
        writer: &str,
        instances: Vec<InstanceDecl>,
    ) -> Vec<InstanceDecl> {
        let omitted = self.omitted_operators(&instances);
        let replaced = self.replaced_for(writer);
        let Some(writer) = self.registry.get(writer) else {
            return instances;
        };
        instances
            .into_iter()
            .zip(&omitted)
            .map(|(inst, omitted)| with_standard_operators(inst, omitted, writer, &replaced))
            .collect()
    }

    /// What the module of each of `instances` declares. Leaves out one that does not load.
    fn instanced_declarations(&mut self, instances: &[InstanceDecl]) -> InstancedDeclarations {
        let mut declarations = InstancedDeclarations::new();
        for name in instances.iter().map(|inst| &inst.module_name) {
            if declarations.contains_key(name) {
                continue;
            }
            let is_known = self.registry.is_standard(name, &self.spec_path)
                || self.registry.load(name, &self.spec_path).is_ok();
            if is_known {
                let declared = self.registry.declared_names(name, &self.spec_path);
                declarations.insert(name.clone(), declared);
            }
        }
        declarations
    }

    /// The error for the first of the names `missing` at an `INSTANCE` in `module`, read
    /// from `path`, that no import before it brings in either.
    fn reject_missing(
        &mut self,
        module: &Spec,
        path: &Path,
        missing: &[MissingName],
    ) -> Result<(), String> {
        if missing.is_empty() {
            return Ok(());
        }
        let imports = self.imports_of(module);
        let mut known: BTreeMap<&Arc<str>, Option<Site>> = BTreeMap::new();
        for MissingName { name, instance } in missing {
            let inst = &module.instances[*instance];
            let from = match known.get(name) {
                Some(from) => *from,
                None => {
                    let from = self.imported_from(name, module, &imports);
                    known.insert(name, from);
                    from
                }
            };
            if from.is_none_or(|from| from >= inst.site) {
                return Err(substitution_error(
                    inst,
                    path,
                    format!(
                        "Substitution missing for symbol {} of module {}",
                        name_shown(name),
                        inst.module_name
                    ),
                ));
            }
        }
        Ok(())
    }

    /// The place in `module` from which `name` is imported there, or [`EVERYWHERE`] if a
    /// module around it imports it. `imports` is [`Self::imports_of`] `module`.
    fn imported_from(
        &mut self,
        name: &str,
        module: &Spec,
        imports: &ImportedNames,
    ) -> Option<Site> {
        let defines = |names: &ScopeNames| names.definitions.contains(name);
        let is_extended = imports.extended.iter().any(|names| {
            names.variables.contains(name) || names.constants.contains(name) || defines(names)
        });
        if is_extended {
            return Some(EVERYWHERE);
        }
        let around = module.nested.as_ref().map(|scope| {
            let unnamed = scope.instances.iter().filter(|other| other.alias.is_none());
            let instanced = unnamed.map(|other| other.module_name.clone());
            scope.extends.iter().cloned().chain(instanced)
        });
        let everywhere: Vec<Arc<str>> = module
            .extends
            .iter()
            .cloned()
            .chain(around.into_iter().flatten())
            .collect();
        if self.is_exported_as_standard(name, &everywhere) {
            return Some(EVERYWHERE);
        }
        let mut seen: BTreeSet<&Arc<str>> = BTreeSet::new();
        imports
            .instanced
            .iter()
            .find(|(_, module, names)| {
                defines(names)
                    || (seen.insert(module)
                        && self.is_exported_as_standard(name, std::slice::from_ref(module)))
            })
            .map(|(site, ..)| *site)
    }

    /// Whether `name` is an operator of a standard module that one of `modules` exports.
    fn is_exported_as_standard(&mut self, name: &str, modules: &[Arc<str>]) -> bool {
        is_standard(
            name,
            &exported_standard_modules(modules, self, &mut Vec::new()),
        )
    }

    /// The names that `module` imports.
    fn imports_of(&mut self, module: &Spec) -> ImportedNames {
        let mut names_of = |name: &Arc<str>| self.registry.exported_names(name, &self.spec_path);
        let extended = module.extends.iter().map(&mut names_of).collect();
        let mut instanced: Vec<_> = module
            .instances
            .iter()
            .filter(|inst| inst.alias.is_none())
            .map(|inst| {
                let names = names_of(&inst.module_name);
                (inst.site, inst.module_name.clone(), names)
            })
            .collect();
        instanced.sort_by_key(|(site, ..)| *site);
        ImportedNames {
            extended,
            instanced,
        }
    }

    /// [`InstanceResolver::reject_early_uses`] of the loaded module `name`.
    fn reject_early_uses_in(&mut self, name: &Arc<str>, links: &[Link]) -> Result<(), String> {
        if links.is_empty() {
            return Ok(());
        }
        let Some(module) = self.registry.get(name).cloned() else {
            return Ok(());
        };
        let path = self
            .registry
            .find_module(name, &self.spec_path)
            .map_err(|error| error.describe(name))?;
        self.reject_early_uses(&module, &path, links)
            .map_err(|error| ModuleError::ParseError(error).describe(name))
    }

    /// The error for a definition, `ASSUME` or `WITH` of `module`, read from
    /// `path`, that uses a name only an unnamed `INSTANCE` written after it brings
    /// in: `links` are the names the unnamed instances of `module` bring in. A
    /// definition a cfg substitution puts in place of another is not one, since
    /// `module` does not write its name there.
    fn reject_early_uses(
        &mut self,
        module: &Spec,
        path: &Path,
        links: &[Link],
    ) -> Result<(), String> {
        let mut first: BTreeMap<&Arc<str>, &Link> = BTreeMap::new();
        for link in links {
            first
                .entry(&link.name)
                .and_modify(|earliest| {
                    if link.origin.1 < earliest.origin.1 {
                        *earliest = link;
                    }
                })
                .or_insert(link);
        }
        let replacements: BTreeSet<&Arc<str>> = module
            .operator_overrides
            .values()
            .flatten()
            .map(|replaced| &replaced.target)
            .collect();
        first.retain(|name, _| !replacements.contains(name));
        if early_use(module, &first).is_none() {
            return Ok(());
        }
        let extended = self
            .registry
            .imported_names(&module.extends, &[], &self.spec_path);
        first.retain(|name, _| !extended.contains(name));
        let Some((user, link)) = self.early_use_with_imports(module, &first) else {
            return Ok(());
        };
        let (line, column) = user.site;
        let (instanced, (instance_line, _)) = &link.origin;
        Err(format!(
            "{}:{line}:{column}: {} uses `{}` before the INSTANCE of {instanced} at line {instance_line}, which defines it",
            path.display(),
            user.what,
            name_shown(&link.name),
        ))
    }

    /// [`early_use`], leaving out in each nested module the names it imports itself
    /// or sees otherwise of the modules around it.
    fn early_use_with_imports<'a>(
        &mut self,
        module: &Spec,
        links: &BTreeMap<&Arc<str>, &'a Link>,
    ) -> Option<(NameUser, &'a Link)> {
        let own = early_use_in(module, links);
        let nested = module.nested_modules.values().filter_map(|nested| {
            let path = &nested.nested.as_ref()?.path;
            let loaded = self.registry.load(path, &self.spec_path).ok()?.clone();
            let imported =
                self.registry
                    .imported_names(&loaded.extends, &loaded.instances, &self.spec_path);
            let mut links = links.clone();
            links.retain(|name, _| !imported.contains(name));
            self.early_use_with_imports(&loaded, &links)
        });
        own.into_iter()
            .chain(nested)
            .min_by_key(|(user, _)| user.site)
    }

    /// The paths by which a module whose named instances are `instances` refers to
    /// them and to theirs.
    fn paths(&mut self, instances: &[InstanceDecl]) -> Vec<NestedPath> {
        nested_paths(
            instances,
            &mut |module| {
                Some(
                    self.registry
                        .exported_names(module, &self.spec_path)
                        .instances
                        .clone(),
                )
            },
            &mut Vec::new(),
        )
    }

    /// The paths that start from the named instances among `links`, which are
    /// `instances` under their keys, renamed to start from the alias `alias_of`
    /// gives the key.
    fn link_paths<'a>(
        &mut self,
        links: impl Iterator<Item = &'a Link>,
        instances: &[InstanceDecl],
        alias_of: impl Fn(&Arc<str>) -> Arc<str>,
    ) -> Vec<(Arc<str>, Expr)> {
        let keys: BTreeMap<&Arc<str>, &Arc<str>> =
            links.map(|link| (&link.name, &link.key)).collect();
        let named: Vec<InstanceDecl> = keys
            .iter()
            .filter_map(|(name, key)| {
                let inst = instances
                    .iter()
                    .find(|inst| inst.alias.as_ref() == Some(*key))?;
                Some(InstanceDecl {
                    alias: Some((*name).clone()),
                    ..inst.clone()
                })
            })
            .collect();
        let paths = self.paths(&named);
        path_renames(&paths, |head| keys.get(head).map(|key| alias_of(key)), &[])
    }

    /// The named instance `inst` of the module `writer`, whose definitions are merged into
    /// those of the root, with its `WITH` expressions referring to what the module
    /// imports by the keys in `imported`, and its implicit substitutions to what the
    /// module sees `LOCAL` by those in `local`, which the root does not see under the
    /// names the implicit substitution looks up.
    fn in_scope(
        &mut self,
        writer: &str,
        inst: &InstanceDecl,
        imported: &[(Arc<str>, Expr)],
        local: &[(Arc<str>, Expr)],
        scopes: &Scopes,
    ) -> InstanceDecl {
        let around = scope_around(scopes, &inst.module_name);
        let implicit = self.implicit_imports(writer, inst, &[&around, local].concat());
        InstanceDecl {
            substitutions: rename_substitutions(inst, imported)
                .into_iter()
                .chain(implicit)
                .collect(),
            ..inst.clone()
        }
    }

    /// What the module `name` gives for each [`crate::ast::around_key`] of the modules nested in
    /// it, with `renamings` for the names that a module importing it does not see.
    fn meanings_around(
        &mut self,
        name: &Arc<str>,
        renamings: &[(Arc<str>, Expr)],
    ) -> Vec<(Arc<str>, Expr)> {
        let Some(module) = self.registry.get(name).cloned() else {
            return Vec::new();
        };
        let nested = nested_module_paths(name, &module);
        let keys: BTreeSet<Arc<str>> = nested
            .iter()
            .flat_map(|path| self.registry.names_for_around(path, &self.spec_path))
            .collect();
        keys.into_iter()
            .filter(|key| crate::ast::name_around(key).is_some_and(|(_, module)| module == *name))
            .filter_map(|key| {
                let meaning = self.registry.meaning_around(&key, &module)?;
                Some((key, substitute_expr(&meaning, renamings)))
            })
            .collect()
    }

    /// The names the cfg replaces for the uses in the module `writer`, with what takes
    /// their place: an implicit substitution is such a use.
    fn replaced_for(&self, writer: &str) -> Vec<(Arc<str>, Expr)> {
        self.registry
            .overrides
            .iter()
            .filter_map(|(name, replacements)| {
                let replaced = parser::replacement_in(replacements, writer)?;
                Some((name.clone(), Expr::Var(replaced.target.clone())))
            })
            .collect()
    }

    /// The implicit substitutions of `inst`, declared in `writer` where `imported` gives the
    /// definitions that unnamed instances bring in by their keys, for the names
    /// its module declares and its `WITH` leaves out.
    fn implicit_imports(
        &mut self,
        writer: &str,
        inst: &InstanceDecl,
        imported: &[(Arc<str>, Expr)],
    ) -> Vec<(Arc<str>, Expr)> {
        let mut seen = self.replaced_for(writer);
        let kept = imported
            .iter()
            .filter(|(name, _)| !seen.iter().any(|(replaced, _)| replaced == name));
        seen.extend(kept.cloned().collect::<Vec<_>>());
        if seen.is_empty()
            || self
                .registry
                .is_standard(&inst.module_name, &self.spec_path)
        {
            return Vec::new();
        }
        let declared =
            self.declared_with_extends(&inst.module_name, declared_names, &mut Vec::new());
        declared_substitutions(&seen, &declared)
            .into_iter()
            .filter(|(name, _)| {
                !inst.params.contains(name)
                    && !inst.substitutions.iter().any(|(target, _)| target == name)
            })
            .collect()
    }

    /// The names `select` gives of module `name` and of the modules it
    /// extends, transitively, each once.
    fn declared_with_extends(
        &mut self,
        name: &Arc<str>,
        select: fn(&Spec) -> Vec<Arc<str>>,
        visiting: &mut Vec<Arc<str>>,
    ) -> Vec<Arc<str>> {
        if visiting.contains(name) {
            return Vec::new();
        }
        let (extends, mut declared) = match self.registry.load(name, &self.spec_path) {
            Ok(module) => (module.extends.clone(), select(module)),
            Err(_) => return Vec::new(),
        };
        visiting.push(name.clone());
        for extended in &extends {
            if self.registry.is_standard(extended, &self.spec_path) {
                continue;
            }
            for declared_name in self.declared_with_extends(extended, select, visiting) {
                if !declared.contains(&declared_name) {
                    declared.push(declared_name);
                }
            }
        }
        visiting.pop();
        declared
    }

    /// The names of the module declaring `nested` that this named instance reads: in the
    /// expressions that replace what its module declares, and what the module declares and
    /// nothing replaces. A nested module can read any name of the ones around it.
    fn names_read_by_instance(&mut self, nested: &InstanceDecl) -> BTreeSet<Arc<str>> {
        let declared =
            self.declared_with_extends(&nested.module_name, declared_names, &mut Vec::new());
        let is_nested = self
            .registry
            .get(&nested.module_name)
            .is_none_or(|module| module.nested.is_some());
        let mut replaced = BTreeSet::new();
        let mut reads = BTreeSet::new();
        for (target, with) in &nested.substitutions {
            if replaced.insert(target) && (is_nested || declared.contains(target)) {
                reads.extend(crate::substitution::names_read_by(with));
            }
        }
        let implicit = declared.iter().filter(|name| !replaced.contains(name));
        reads.extend(implicit.cloned());
        reads
    }

    /// Module `name` instanced with `substitutions`: the names it exports, linked
    /// to its definitions under fresh keys, together with the definitions of the
    /// modules it extends and instances, all rewritten so that every name refers
    /// to the definition in scope where it was written. The `substitutions` are
    /// written in a module with the variables `scope_vars`, or the module is
    /// extended (`None`) and shares the variables of the module extending it.
    /// `None` when the module cannot be found or read.
    fn instantiate(
        &mut self,
        name: &Arc<str>,
        substitutions: &[(Arc<str>, Expr)],
        scope_vars: Option<&[Arc<str>]>,
        loading: &mut Vec<Arc<str>>,
    ) -> Result<Option<Imports>, String> {
        if loading.contains(name) {
            return Err(ModuleError::cycle(loading, name).describe(name));
        }
        let module = match self.registry.load(name, &self.spec_path) {
            Ok(module) => module,
            Err(error @ ModuleError::ParseError(_)) => return Err(error.describe(name)),
            Err(_) => {
                self.defer(name);
                return Ok(None);
            }
        };
        let around = module.nested.clone();
        let is_nested = around.is_some();
        let local_definitions: BTreeSet<Arc<str>> = module
            .definitions
            .keys()
            .filter(|op| module.defines_local(op))
            .cloned()
            .collect();
        let captured = captured_names(module);
        let (extends, instances, definitions, theorem_names, infix_symbols) = (
            module.extends.clone(),
            module.instances.clone(),
            module.definitions.clone(),
            module.theorem_names.clone(),
            module.infix_symbols.clone(),
        );
        let inherited: BTreeSet<Arc<str>> = inherited_infix_symbols(
            &extends,
            around.as_deref(),
            &instances,
            &mut self.registry,
            &self.spec_path,
        )
        .difference(&infix_symbols)
        .cloned()
        .collect();
        let (definitions, instances) = match inherited.is_empty() {
            true => (definitions, instances),
            false => {
                let reparsed =
                    self.registry
                        .reparse_with_infix_symbols(name, &self.spec_path, inherited)?;
                (reparsed.definitions.clone(), reparsed.instances.clone())
            }
        };
        let instances = self.giving_standard_operators(name, instances);
        let declared = self.declared_with_extends(name, declared_names, &mut Vec::new());
        let module_vars =
            self.declared_with_extends(name, |module| module.vars.clone(), &mut Vec::new());
        loading.push(name.clone());
        let mut inner = Imports::default();
        for extended in &extends {
            if self.registry.is_standard(extended, &self.spec_path) {
                self.defer(extended);
            } else {
                let around = scope_around(&inner.scopes, extended);
                let Some(instance) = self.instantiate(extended, &around, None, loading)? else {
                    continue;
                };
                inner.scoped.extend(instance.scoped);
                inner.links.extend(instance.links);
                inner.instances.extend(instance.instances);
                inner.scopes.extend(instance.scopes);
            }
        }
        let importer = Importer {
            name,
            instances: &instances,
            vars: &module_vars,
            captured: &captured,
            scopes: &inner.scopes,
            own: &[],
            is_seen: &|_| false,
            conflicts: &BTreeSet::new(),
            merged: false,
        };
        let imports = self.imports(&importer, loading)?;
        self.reject_early_uses_in(name, &imports.links)?;
        inner.scoped.extend(imports.scoped);
        inner.links.extend(imports.links);
        inner.instances.extend(imports.instances);
        loading.pop();
        let merged_paths = match scope_vars {
            Some(_) => self.paths(&inner.instances),
            None => Vec::new(),
        };

        let copy = self.next_copy();
        let names = InstanceNames::Copy {
            module: name,
            copy: &copy,
            is_in_root: self.is_root && loading.is_empty(),
        };
        let abstract_key = |key: &str| names.abstract_key(key);
        let own_links: Vec<Link> = definitions
            .keys()
            .map(|op| Link {
                name: op.clone(),
                key: format!("{name}!{op}#{copy}").into(),
                local: local_definitions.contains(op),
                theorem: theorem_names.contains(op),
                origin: (name.clone(), (0, 0)),
            })
            .collect();
        let in_scope: Vec<&Link> = inner
            .links
            .iter()
            .filter(|link| {
                !definitions.contains_key(&link.name) && !declares_instance(&instances, &link.name)
            })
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
        let own_paths = self.paths(&instances);
        let imported_paths = self.link_paths(in_scope.iter().copied(), &inner.instances, |key| {
            key.clone()
        });
        let imported_twins = self.link_paths(in_scope.iter().copied(), &inner.instances, |key| {
            abstract_key(key)
        });
        let path_renamings = path_renames(
            &own_paths,
            |head| {
                own_instances
                    .iter()
                    .find(|(_, nested)| nested.alias.as_ref() == Some(head))
                    .map(|(key, _)| key.clone())
            },
            &[],
        )
        .into_iter()
        .chain(imported_paths.iter().cloned())
        .collect::<Vec<_>>();
        let renamings: Vec<(Arc<str>, Expr)> = substitutions
            .iter()
            .cloned()
            .chain(in_scope.iter().map(|link| link.renaming()))
            .chain(path_renamings.iter().cloned())
            .collect();
        let implicit = self.replaced_for(name);
        let is_replaced = |target: &Arc<str>| implicit.iter().any(|(name, _)| name == target);
        let written = in_scope
            .iter()
            .map(|link| link.renaming())
            .filter(|(target, _)| !is_replaced(target));
        let inherited: Vec<(Arc<str>, Expr)> = declared_substitutions(substitutions, &declared)
            .into_iter()
            .chain(written)
            .chain(implicit.iter().cloned())
            .collect();
        let nested_instances: Vec<InstanceDecl> = own_instances
            .iter()
            .map(|(key, nested)| InstanceDecl {
                alias: Some(key.clone()),
                ..(*nested).clone()
            })
            .chain(inner.instances)
            .collect();
        let own_twin = |head: &Arc<str>| {
            own_instances
                .iter()
                .find(|(_, nested)| nested.alias.as_ref() == Some(head))
                .map(|(key, _)| abstract_key(key))
        };
        let varying = match scope_vars {
            Some(_) => {
                let own = own_links.iter().filter_map(|link| {
                    let (_, body) = definitions.get(&link.name)?;
                    Some(NamedPart {
                        names: vec![&link.name, &link.key],
                        reads: crate::substitution::names_read_by(body),
                    })
                });
                let copied = inner.scoped.iter().map(|(key, (_, body))| NamedPart {
                    names: vec![key],
                    reads: crate::substitution::names_read_by(body),
                });
                let imported = in_scope.iter().map(|link| NamedPart {
                    names: vec![&link.name],
                    reads: BTreeSet::from([link.key.clone()]),
                });
                let named = nested_instances.iter().filter_map(|nested| {
                    let key = nested.alias.as_ref()?;
                    let own = own_instances.iter().find(|(own, _)| own == key);
                    let written = own.and_then(|(_, nested)| nested.alias.as_ref());
                    Some(NamedPart {
                        names: written.into_iter().chain([key]).collect(),
                        reads: self.names_read_by_instance(nested),
                    })
                });
                varying_names(
                    &module_vars,
                    own.chain(copied).chain(imported).chain(named).collect(),
                )
            }
            None => BTreeSet::new(),
        };
        let starts_varying = |path: &Arc<str>| {
            varying.contains(path)
                || path
                    .match_indices('!')
                    .any(|(end, _)| varying.contains(&path[..end]))
        };
        let abstraction = scope_vars
            .and_then(|scope_vars| {
                InstanceAbstraction::new(
                    &module_vars,
                    &declared,
                    substitutions,
                    scope_vars,
                    names,
                    in_scope
                        .iter()
                        .map(|link| {
                            let body = definitions
                                .get(&link.name)
                                .filter(|_| own_links.iter().any(|own| own.key == link.key))
                                .or_else(|| inner.scoped.get(&link.key))
                                .and_then(zero_arity_body);
                            (link.name.clone(), link.key.clone(), body)
                        })
                        .chain(inner.scoped.iter().map(|(key, definition)| {
                            (key.clone(), key.clone(), zero_arity_body(definition))
                        }))
                        .filter(|(name, ..)| varying.contains(name)),
                    path_renames(&own_paths, own_twin, &[])
                        .into_iter()
                        .chain(imported_twins)
                        .chain(path_renames(
                            &merged_paths,
                            |alias| Some(abstract_key(alias)),
                            &[],
                        ))
                        .filter(|(path, _)| starts_varying(path))
                        .collect(),
                )
            })
            .map(|abstraction| abstraction.with_instances(&nested_instances))
            .filter(|abstraction| {
                let mut bodies = definitions.values().chain(inner.scoped.values());
                abstraction.is_used_by_instances()
                    || bodies.any(|(_, body)| abstraction.applies_to(body))
            })
            .map(|abstraction| match scope_vars {
                Some(scope_vars)
                    if is_nested && own_paths.is_empty() && merged_paths.is_empty() =>
                {
                    let used = used_variables(
                        &module_vars,
                        definitions.values().chain(inner.scoped.values()),
                    );
                    abstraction.with_used_variables(&used, substitutions, scope_vars)
                }
                _ => abstraction,
            });
        let substitute = || {
            (
                substitute_definitions(&inner.scoped, &renamings),
                substitute_definitions(&definitions, &renamings),
            )
        };
        let (mut scoped, own) = match &abstraction {
            Some(abstraction) => abstraction.substituting(substitute),
            None => substitute(),
        };
        for link in &own_links {
            if let Some(definition) = own.get(&link.name) {
                scoped.insert(link.key.clone(), definition.clone());
            }
        }
        if let Some(abstraction) = &abstraction {
            let abstract_copy = |(params, body): &(Vec<Arc<str>>, Arc<Expr>)| {
                let (params, body) = abstraction.abstract_operator(params, body, &renamings);
                (params, Arc::new(body))
            };
            for (key, definition) in &inner.scoped {
                if varying.contains(key) {
                    scoped.insert(abstract_key(key), abstract_copy(definition));
                }
            }
            for link in own_links.iter().filter(|link| varying.contains(&link.key)) {
                if let Some(definition) = definitions.get(&link.name) {
                    scoped.insert(abstract_key(&link.key), abstract_copy(definition));
                }
            }
        }
        let inherited_by = |nested: &InstanceDecl| {
            let instanced = self.registry.get(&nested.module_name);
            [
                scope_around(&inner.scopes, &nested.module_name),
                inherited.clone(),
                enclosing_instances(&path_renamings, instanced),
            ]
            .concat()
        };
        let twins: Vec<InstanceDecl> = match &abstraction {
            Some(abstraction) => {
                let twin_renamings = abstraction.abstract_substitutions(&renamings);
                nested_instances
                    .iter()
                    .filter_map(|nested| {
                        let alias = nested
                            .alias
                            .as_ref()
                            .filter(|alias| varying.contains(*alias))?;
                        let twin_inherited =
                            abstraction.abstract_substitutions(&inherited_by(nested));
                        let twin = InstanceDecl {
                            alias: Some(abstract_key(alias)),
                            ..nested.clone()
                        };
                        Some(scoped_instance(
                            twin,
                            &[],
                            &twin_renamings,
                            &twin_inherited,
                            None,
                        ))
                    })
                    .collect()
            }
            None => Vec::new(),
        };
        let nested_instances = nested_instances
            .into_iter()
            .map(|nested| {
                let inherited = inherited_by(&nested);
                scoped_instance(nested, &[], &renamings, &inherited, abstraction.as_ref())
            })
            .chain(twins)
            .collect();
        let instance_links = own_instances.iter().filter_map(|(key, nested)| {
            Some(Link {
                name: nested.alias.clone()?,
                key: key.clone(),
                local: nested.local,
                theorem: false,
                origin: (name.clone(), (0, 0)),
            })
        });
        let links: Vec<Link> = in_scope
            .into_iter()
            .cloned()
            .chain(instance_links)
            .collect();
        let mut links = first_links(&links, |_| false);
        links.retain(|link| {
            !link.local && self.registry.can_show(name, &link.name, &self.spec_path)
        });
        let meanings = self.meanings_around(name, &renamings);
        inner
            .scopes
            .insert(name.clone(), [renamings, meanings].concat());
        Ok(Some(Imports {
            links,
            scoped,
            instances: nested_instances,
            scopes: inner.scopes,
        }))
    }
}

/// A definition or a named instance of a module: the names it is known by there, and the
/// names it reads.
struct NamedPart<'a> {
    names: Vec<&'a Arc<str>>,
    reads: BTreeSet<Arc<str>>,
}

/// `vars` and the names of the `parts` that depend on them, through others or not.
fn varying_names(vars: &[Arc<str>], parts: Vec<NamedPart>) -> BTreeSet<Arc<str>> {
    let mut readers: BTreeMap<&Arc<str>, Vec<&Arc<str>>> = BTreeMap::new();
    for part in &parts {
        for read in &part.reads {
            readers.entry(read).or_default().extend(&part.names);
        }
    }
    let mut varying: BTreeSet<Arc<str>> = vars.iter().cloned().collect();
    let mut pending: Vec<&Arc<str>> = vars.iter().collect();
    while let Some(name) = pending.pop() {
        for reader in readers.get(name).into_iter().flatten() {
            if varying.insert(Arc::clone(reader)) {
                pending.push(reader);
            }
        }
    }
    varying
}

fn zero_arity_body((params, body): &(Vec<Arc<str>>, Arc<Expr>)) -> Option<Arc<Expr>> {
    params.is_empty().then(|| body.clone())
}

/// The [`InstanceAbstraction`] of the instance `alias` of `module` with
/// `substitutions`, written in a module with the variables `scope_vars`, whose
/// definitions are `definitions` under their keys and whose named instances are
/// reached through `instances`.
fn definitions_abstraction(
    module: &Spec,
    substitutions: &[(Arc<str>, Expr)],
    scope_vars: &[Arc<str>],
    alias: &str,
    definitions: &DefinitionMap,
    instances: Vec<(Arc<str>, Expr)>,
) -> Option<InstanceAbstraction> {
    let used = (module.nested.is_some() && instances.is_empty())
        .then(|| used_variables(&module.vars, definitions.values()));
    let abstraction = InstanceAbstraction::new(
        &module.vars,
        &module.constants,
        substitutions,
        scope_vars,
        InstanceNames::Alias(alias),
        definitions
            .iter()
            .map(|(key, definition)| (key.clone(), key.clone(), zero_arity_body(definition))),
        instances,
    )?
    .with_instances(&module.instances);
    Some(match used {
        Some(used) => abstraction.with_used_variables(&used, substitutions, scope_vars),
        None => abstraction,
    })
}

/// The ones of `vars` that `definitions` name, primed or not.
fn used_variables<'a>(
    vars: &[Arc<str>],
    definitions: impl Iterator<Item = &'a (Vec<Arc<str>>, Arc<Expr>)> + Clone,
) -> Vec<Arc<str>> {
    vars.iter()
        .filter(|var| {
            let marker = [((*var).clone(), Expr::Lit(crate::ast::Value::Bool(true)))];
            definitions.clone().any(|(params, body)| {
                !params.contains(var) && substitute_expr(body, &marker) != **body
            })
        })
        .cloned()
        .collect()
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
        .map(Link::renaming)
        .collect()
}

/// The names that `module`, which has `instances`, uses through each of them, by its alias:
/// operators of it and instances nested in it.
fn uses_through_instances(
    module: &Spec,
    instances: &[InstanceDecl],
) -> BTreeMap<Arc<str>, BTreeSet<Arc<str>>> {
    let mut module = module.clone();
    let checked = crate::primed_bindings::checked_expressions(&mut module);
    let checked: Vec<Expr> = checked.into_iter().map(|(_, expr)| expr.clone()).collect();
    let given = instances.iter().flat_map(|inst| &inst.substitutions);
    let definitions = module.definitions.values();
    let aliases: BTreeSet<&str> = instances
        .iter()
        .filter_map(|inst| inst.alias.as_deref())
        .collect();
    let used = (definitions.map(|(_, body)| body.as_ref()))
        .chain(given.map(|(_, expr)| expr))
        .chain(&checked)
        .chain(&module.assumes)
        .flat_map(|expr| crate::eval::free_uses(expr, &[]));
    let mut uses: BTreeMap<Arc<str>, BTreeSet<Arc<str>>> = BTreeMap::new();
    for used in used {
        let Some(path) = used.instance else {
            continue;
        };
        let ends = path.match_indices('!').map(|(end, _)| end);
        for end in ends.chain([path.len()]) {
            let Some(alias) = aliases.get(&path[..end]) else {
                continue;
            };
            let name = match path[end..].strip_prefix('!') {
                Some(nested) => nested.split('!').next().map(Arc::from),
                None => Some(used.name.clone()),
            };
            uses.entry(Arc::from(*alias)).or_default().extend(name);
        }
    }
    uses
}

/// Applies `renamings` to what `module` defines, assumes, checks and substitutes.
fn rename_in_module(module: &mut Spec, renamings: &[(Arc<str>, Expr)]) {
    if renamings.is_empty() {
        return;
    }
    module.definitions = substitute_definitions(&module.definitions, renamings);
    for inst in &mut module.instances {
        inst.substitutions = rename_substitutions(inst, renamings);
    }
    for (_, expr) in crate::primed_bindings::checked_expressions(module) {
        *expr = substitute_expr(expr, renamings);
    }
    for assume in &mut module.assumes {
        *assume = substitute_expr(assume, renamings);
    }
}

/// Replaces each name in the nested `module` by the [`crate::ast::around_key`] paired with it,
/// which `module` then sees of the modules around it.
fn name_apart(module: &mut Spec, keys: Vec<(Arc<str>, Arc<str>)>) {
    let renamings: Vec<(Arc<str>, Expr)> = (keys.iter())
        .map(|(name, key)| (name.clone(), Expr::Var(key.clone())))
        .collect();
    rename_in_module(module, &renamings);
    for (_, key) in keys {
        module.capture(key);
    }
}

/// The substitutions of `inst` with `renamings` applied to their expressions,
/// except for the names its parameters bind.
fn rename_substitutions(
    inst: &InstanceDecl,
    renamings: &[(Arc<str>, Expr)],
) -> Vec<(Arc<str>, Expr)> {
    let free: Vec<(Arc<str>, Expr)> = renamings
        .iter()
        .filter(|(name, _)| !inst.params.contains(name))
        .cloned()
        .collect();
    inst.substitutions
        .iter()
        .map(|(target, expr)| (target.clone(), substitute_expr(expr, &free)))
        .collect()
}

/// `definitions` of the instance `alias` with each definition also under its
/// [`instance_key`], and every reference to it in the definitions renamed to
/// that key: a constant, bound variable or definition of the caller with the same
/// name then cannot stand in for the instance's definition, nor the instance's
/// for a name of the caller that a `WITH` expression uses. A definition named in
/// `hidden` is one the instance does not show: it is kept only under the
/// [`shown_name`] that no `alias!op` names.
fn scope_definitions(
    alias: &Arc<str>,
    module: &str,
    definitions: &DefinitionMap,
    declared: &[Arc<str>],
    hidden: &BTreeSet<Arc<str>>,
) -> DefinitionMap {
    let keys: Vec<(Arc<str>, Arc<str>)> = definitions
        .keys()
        .map(|name| {
            let shown = shown_name(module, name, hidden);
            (name.clone(), instance_key(alias, &shown))
        })
        .collect();
    let renamings = definition_renamings(
        keys.iter()
            .map(|(name, key)| (name.clone(), Expr::Var(key.clone()))),
        declared,
    );
    let mut scoped = substitute_definitions(definitions, &renamings);
    for (name, key) in keys {
        let definition = match hidden.contains(&name) {
            true => scoped.remove(&name),
            false => scoped.get(&name).cloned(),
        };
        if let Some(definition) = definition {
            scoped.insert(key, definition);
        }
    }
    scoped
}

/// The operator of an instance of `module` that its definition `name` is: one that
/// no source names when it is among the `hidden` ones.
fn shown_name(module: &str, name: &Arc<str>, hidden: &BTreeSet<Arc<str>>) -> Arc<str> {
    match hidden.contains(name) {
        true => crate::ast::local_key(name, module),
        false => name.clone(),
    }
}

/// Whether importing `modules` gives the operator with the key `name` of the module `writer`.
fn gives_any(modules: &BTreeSet<Arc<str>>, writer: &str, name: &str) -> bool {
    modules
        .iter()
        .any(|module| crate::stdlib::gives(module, writer, name))
}

/// Whether one of the standard `modules` defines `name`.
fn is_standard(name: &str, modules: &BTreeSet<Arc<str>>) -> bool {
    let is_given = |writer: &str| gives_any(modules, writer, name);
    match name {
        "Nat" => is_given("Naturals"),
        "Int" => is_given("Integers"),
        _ => {
            parser::builtin_arity(name).is_some()
                || STANDARD_INFIX_OPERATORS.iter().any(|(module, symbol, _)| {
                    infix_symbol(name) == Some(*symbol) && is_given(module)
                })
        }
    }
}

/// The definitions of the operators of the standard `modules` that `definitions` does not hold
/// under their keys: what `I!+(a, b)` applies when the module of `I` imports Naturals and does
/// not define `+`, and `I!Len(s)` when it imports Sequences. As in TLC, a replacement of the
/// operator by the cfg of `registry` counts for them if it is scoped to a module. The operators
/// of TLC can have an effect or change from one use to the next, which is asked of all that an
/// instance holds, so only those that some module applies through an instance are there.
fn standard_definitions(
    modules: &BTreeSet<Arc<str>>,
    definitions: &DefinitionMap,
    registry: &ModuleRegistry,
    key: impl Fn(Arc<str>) -> Arc<str>,
) -> DefinitionMap {
    let params: [Arc<str>; 2] = ["lhs$".into(), "rhs$".into()];
    let replaced = |name: &str, params: &[Arc<str>], body: Expr| {
        let mut replacements = registry.overrides.get(name).into_iter().flatten();
        let scoped = replacements.find(|r| r.home.is_none() && !r.names_for_root);
        match scoped.map(|replacement| replacement.target.clone()) {
            None => body,
            Some(target) if params.is_empty() => Expr::Var(target),
            Some(target) => Expr::FnCall(target, params.iter().cloned().map(Expr::Var).collect()),
        }
    };
    let named = parser::standard_names()
        .filter(|name| {
            crate::stdlib::defining_module(name).is_some_and(|module| {
                gives_any(modules, module, name)
                    && (module != "TLC" || registry.selects_operator(name))
            })
        })
        .map(|name| (key(name.into()), name))
        .filter(|(key, _)| !definitions.contains_key(key))
        .filter_map(|(key, name)| {
            let (params, body) = parser::builtin_definition(name)?;
            let body = replaced(name, &params, body);
            Some((key, (params, Arc::new(body))))
        });
    STANDARD_INFIX_OPERATORS
        .iter()
        .filter(|(module, symbol, _)| gives_any(modules, module, &infix_key(symbol)))
        .map(|(_, symbol, operator)| (key(infix_key(symbol)), operator))
        .filter(|(key, _)| !definitions.contains_key(key))
        .map(|(key, operator)| {
            let operand = |param: &Arc<str>| Box::new(Expr::Var(param.clone()));
            let body = operator(operand(&params[0]), operand(&params[1]));
            (key, (params.to_vec(), Arc::new(body)))
        })
        .chain(named)
        .collect()
}

/// `renamings` of definitions by name, except those of names `declared` as a variable or
/// constant, which then name that.
fn definition_renamings(
    renamings: impl Iterator<Item = (Arc<str>, Expr)>,
    declared: &[Arc<str>],
) -> Vec<(Arc<str>, Expr)> {
    renamings
        .filter(|(name, _)| !declared.contains(name))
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
/// substitution, which refer to the instanced module's. When the instance has
/// the parameters `outer`, `nested` takes them before its own, so `Q(x)` in the
/// module of `P(k)` becomes `P!Q(k, x)`; an own parameter that is one of
/// `outer`, or a name `renamings` or `inherited` replace or use, is renamed to
/// a fresh name, so that neither captures nor replaces it. `ENABLED` in the `WITH`
/// expressions is rewritten as `abstraction` defines.
fn scoped_instance(
    nested: InstanceDecl,
    outer: &[Arc<str>],
    renamings: &[(Arc<str>, Expr)],
    inherited: &[(Arc<str>, Expr)],
    abstraction: Option<&InstanceAbstraction>,
) -> InstanceDecl {
    let used = |name: &Arc<str>| {
        outer.contains(name)
            || renamings
                .iter()
                .chain(inherited)
                .any(|(target, replacement)| {
                    target == name || crate::eval::uses_name(replacement, name)
                })
    };
    let params: Vec<Arc<str>> = nested
        .params
        .iter()
        .map(|param| match used(param) {
            true => crate::substitution::fresh_name(param, |candidate| {
                used(candidate) || nested.params.contains(candidate)
            }),
            false => param.clone(),
        })
        .collect();
    let fresh: Vec<(Arc<str>, Expr)> = nested
        .params
        .iter()
        .zip(&params)
        .filter(|(param, renamed)| param != renamed)
        .map(|(param, renamed)| (param.clone(), Expr::Var(renamed.clone())))
        .collect();
    let renamings: Vec<(Arc<str>, Expr)> = fresh.iter().chain(renamings).cloned().collect();
    let written: Vec<(Arc<str>, Expr)> = nested
        .substitutions
        .iter()
        .map(|(target, expr)| {
            let substitute = || substitute_expr(expr, &renamings);
            let substituted = match abstraction {
                Some(abstraction) => abstraction.substituting_under(&nested.params, substitute),
                None => substitute(),
            };
            (target.clone(), substituted)
        })
        .collect();
    let explicit: Vec<(Arc<str>, Expr)> = written
        .iter()
        .cloned()
        .chain(
            fresh
                .into_iter()
                .filter(|(param, _)| !written.iter().any(|(own, _)| own == param)),
        )
        .collect();
    let implicit = inherited
        .iter()
        .filter(|(target, _)| !explicit.iter().any(|(own, _)| own == target))
        .cloned();
    let substitutions = explicit.iter().cloned().chain(implicit).collect();
    InstanceDecl {
        params: outer.iter().cloned().chain(params).collect(),
        substitutions,
        local: false,
        ..nested
    }
}

/// The names of `links` that `definitions` does not define, each with the key of
/// the definition it stands for.
fn renamings<'a>(
    definitions: &DefinitionMap,
    links: impl Iterator<Item = &'a Link>,
) -> Vec<(Arc<str>, Expr)> {
    links
        .filter(|link| !definitions.contains_key(&link.name))
        .map(Link::renaming)
        .collect()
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

type AbstractStates = BTreeMap<Arc<str>, crate::refinement::AbstractState>;
pub type InstanceResolution = (
    BTreeMap<Arc<str>, Definitions>,
    ParameterizedInstances,
    AbstractStates,
);

/// The substitutions of `paths` for the instances of the module around it that
/// the nested module `module` sees, which it declares ([`Spec::nested`]).
fn enclosing_instances(paths: &[(Arc<str>, Expr)], module: Option<&Spec>) -> Vec<(Arc<str>, Expr)> {
    module
        .filter(|module| module.nested.is_some())
        .map(|module| declared_substitutions(paths, &module.constants))
        .unwrap_or_default()
}

/// The name under which `inner`, a named instance declared in a module, is
/// resolved when that module is instanced as `outer`: `I!J` for `J` in the
/// module of `I == INSTANCE M`.
fn nested_alias(outer: &Arc<str>, inner: &Arc<str>) -> Arc<str> {
    format!("{outer}!{inner}").into()
}

/// The alias of the abstract twin of `I!J`, for `inner` the named instance `J`
/// declared in the module of the instance `outer` `I`: what `ENABLED` written
/// in that module reaches `J` through (see [`InstanceAbstraction`]).
fn twin_alias(outer: &Arc<str>, inner: &Arc<str>) -> Arc<str> {
    InstanceAbstraction::abstract_key(&nested_alias(outer, inner))
}

/// The variables in scope where the `WITH` expressions of an instance with the
/// parameters `params` are written: the root variables `root_vars` its
/// parameters do not hide.
fn instance_scope_vars(root_vars: &[Arc<str>], params: &[Arc<str>]) -> Vec<Arc<str>> {
    root_vars
        .iter()
        .filter(|var| !params.contains(var))
        .cloned()
        .collect()
}

/// A path by which a module refers to one of its named instances or to theirs
/// in turn, `J`, `J!K`, ..., with the instance it starts from and the number of
/// arguments the instances along it take together, which a use of the path
/// passes in order (`Q(a)!K(b)!Op` is `Q!K(a, b)!Op`).
struct NestedPath {
    head: Arc<str>,
    path: Arc<str>,
    arity: usize,
}

/// Every [`NestedPath`] of a module whose named instances are `instances`;
/// `lookup` gives the named instances of a module, and `enclosing` the modules
/// the path is already inside of.
fn nested_paths(
    instances: &[InstanceDecl],
    lookup: &mut dyn FnMut(&Arc<str>) -> Option<Vec<InstanceDecl>>,
    enclosing: &mut Vec<Arc<str>>,
) -> Vec<NestedPath> {
    let mut paths = Vec::new();
    for nested in instances.iter().filter(|nested| is_nested_instance(nested)) {
        let Some(head) = nested.alias.as_ref() else {
            continue;
        };
        paths.push(NestedPath {
            head: head.clone(),
            path: head.clone(),
            arity: nested.params.len(),
        });
        if enclosing.contains(&nested.module_name) {
            continue;
        }
        let Some(inner) = lookup(&nested.module_name) else {
            continue;
        };
        enclosing.push(nested.module_name.clone());
        for inner_path in nested_paths(&inner, lookup, enclosing) {
            paths.push(NestedPath {
                head: head.clone(),
                path: format!("{head}!{}", inner_path.path).into(),
                arity: nested.params.len() + inner_path.arity,
            });
        }
        enclosing.pop();
    }
    paths
}

/// Each of `paths` renamed to start from the alias `alias_of` gives the
/// instance it starts from, so `J!K` follows `J` to `I!J!K`, as the
/// [`instance_reference`] of an instance with the parameters `outer`.
fn path_renames(
    paths: &[NestedPath],
    alias_of: impl Fn(&Arc<str>) -> Option<Arc<str>>,
    outer: &[Arc<str>],
) -> Vec<(Arc<str>, Expr)> {
    paths
        .iter()
        .filter_map(|nested| {
            let alias = alias_of(&nested.head)?;
            let rest = &nested.path[nested.head.len()..];
            let reference =
                instance_reference(format!("{alias}{rest}").into(), outer, nested.arity);
            Some((nested.path.clone(), reference))
        })
        .collect()
}

/// What replaces a path to the instance `name` in a module instanced with the
/// parameters `outer`, when the path is written with `arity` arguments of its
/// own: `name` itself without `outer`, keeping the written arguments; otherwise
/// a call with `outer` first, as an operator of the written arguments when
/// there are some, so `J` becomes `P!J(k)` and `Q(a)` becomes `P!Q(k, a)` in the
/// module of `P(k) == INSTANCE M`.
fn instance_reference(name: Arc<str>, outer: &[Arc<str>], arity: usize) -> Expr {
    if outer.is_empty() {
        return Expr::Var(name);
    }
    let written: Vec<Arc<str>> = (0..arity).map(|i| format!("arg${i}").into()).collect();
    let args = outer
        .iter()
        .chain(&written)
        .cloned()
        .map(Expr::Var)
        .collect();
    let call = Expr::FnCall(name, args);
    match written.is_empty() {
        true => call,
        false => Expr::Lambda(written, Box::new(call)),
    }
}

/// Substitutions `name <- expr`, in order.
type Substitutions = Vec<(Arc<str>, Expr)>;

/// The parameters of an instance `P(params) == INSTANCE M WITH substitutions`
/// and its substitutions, with each parameter named like a constant or
/// variable `M` declares, or like a name the substitutions replace (a named
/// instance `M` declares, renamed to its path), renamed apart, so that
/// substituting an argument for the parameter reaches only the `WITH`
/// expressions, never `M`'s own name; where the `WITH` leaves a constant or
/// variable to the implicit substitution, it is substituted by the parameter,
/// as TLA+ reads `P(k) == INSTANCE M` for `M`'s `k`.
fn parameters_apart(
    params: &[Arc<str>],
    substitutions: &[(Arc<str>, Expr)],
    declared: &[Arc<str>],
    module_defs: &Definitions,
) -> (Vec<Arc<str>>, Substitutions) {
    let apart = |name: &Arc<str>| {
        declared.contains(name) || substitutions.iter().any(|(target, _)| target == name)
    };
    let clashes = |name: &Arc<str>| {
        apart(name)
            || params.contains(name)
            || substitutions
                .iter()
                .any(|(_, expr)| crate::eval::uses_name(expr, name))
            || module_defs
                .values()
                .any(|(_, body)| crate::eval::uses_name(body, name))
    };
    let renamed: Vec<Arc<str>> = params
        .iter()
        .map(|param| match apart(param) {
            true => crate::substitution::fresh_name(param, clashes),
            false => param.clone(),
        })
        .collect();
    let fresh: Vec<(Arc<str>, Expr)> = params
        .iter()
        .zip(&renamed)
        .filter(|(param, renamed)| param != renamed)
        .map(|(param, renamed)| (param.clone(), Expr::Var(renamed.clone())))
        .collect();
    let written: Substitutions = substitutions
        .iter()
        .map(|(target, expr)| (target.clone(), substitute_expr(expr, &fresh)))
        .collect();
    let implicit: Vec<(Arc<str>, Expr)> = fresh
        .into_iter()
        .filter(|(param, _)| !written.iter().any(|(target, _)| target == param))
        .collect();
    (renamed, written.into_iter().chain(implicit).collect())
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

/// A named instance, resolved per instance of the module that declares it.
fn is_nested_instance(nested: &InstanceDecl) -> bool {
    nested.alias.is_some()
}

/// The named instances `J == INSTANCE N WITH ...` declared in `module`, the
/// module of the named instance `inst`, as instances of their own under `I!J`,
/// taking `inst`'s parameters before their own (see [`scoped_instance`]): with
/// `inst`'s substitutions for the names `module` declares applied to their
/// `WITH` expressions, and inherited for the names they leave to the implicit
/// substitution, which refer to `module`'s. When `ENABLED` or fairness written
/// in `module` may be abstracted ([`InstanceAbstraction`]), each also has its
/// abstract twin, under [`twin_alias`], whose `WITH` expressions see `module`'s
/// variables by the fresh names `ENABLED` binds, in a root module with the
/// variables `root_vars`. Those of an unnamed instance are found by
/// [`merge_extended_declarations`], which scopes each copy of the module.
pub fn declared_instances(
    inst: &InstanceDecl,
    module: &Spec,
    registry: &ModuleRegistry,
    root_vars: &[Arc<str>],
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
    let outer_reference = instance_reference(outer.clone(), &inst.params, 0);
    let hidden = registry.hidden_definitions(&inst.module_name);
    let shown = |name: &Arc<str>| shown_name(&inst.module_name, name, &hidden);
    let own_definitions = definition_renamings(
        module.definitions.keys().map(|name| {
            let qualified =
                Expr::QualifiedCall(Box::new(outer_reference.clone()), shown(name), Vec::new());
            (name.clone(), qualified)
        }),
        &declared_names(module),
    );
    let own_paths = path_renames(
        &paths,
        |head| Some(registry.nested_use(&inst.module_name, outer, head)),
        &inst.params,
    );
    let twin_paths = path_renames(&paths, |head| Some(twin_alias(outer, head)), &inst.params);
    let renamings: Vec<(Arc<str>, Expr)> = inherited
        .iter()
        .chain(&own_paths)
        .chain(&own_definitions)
        .cloned()
        .collect();
    let twins = (!module.vars.is_empty()
        && (crate::substitution::substitute_enabled(&module.instances)
            || module
                .definitions
                .values()
                .any(|(_, body)| crate::eval::mentions_enabled(body))))
    .then(|| {
        let declared = declared_names(module);
        let kept_params: Vec<Arc<str>> = inst
            .params
            .iter()
            .filter(|param| {
                !declared.contains(param)
                    && !inst
                        .substitutions
                        .iter()
                        .any(|(target, _)| target == *param)
                    && !paths.iter().any(|nested| nested.path == **param)
            })
            .cloned()
            .collect();
        let scope_vars = instance_scope_vars(root_vars, &kept_params);
        let fresh_vars: Vec<(Arc<str>, Expr)> = module
            .vars
            .iter()
            .map(|var| {
                let fresh = InstanceAbstraction::fresh_variable(outer, var, &scope_vars);
                (var.clone(), Expr::Var(fresh))
            })
            .collect();
        let abstract_definitions = definition_renamings(
            module.definitions.keys().map(|name| {
                let qualified = Expr::QualifiedCall(
                    Box::new(outer_reference.clone()),
                    InstanceAbstraction::abstract_key(&shown(name)),
                    Vec::new(),
                );
                (name.clone(), qualified)
            }),
            &declared,
        );
        let variable_tuples: Vec<(Arc<str>, Arc<Expr>)> = module
            .definitions
            .iter()
            .filter_map(|(name, definition)| Some((name.clone(), zero_arity_body(definition)?)))
            .filter(|(_, body)| crate::substitution::is_variable_tuple(body))
            .collect();
        let abstract_definitions = crate::substitution::with_variable_tuples(
            [fresh_vars.clone(), abstract_definitions].concat(),
            &variable_tuples,
        )
        .split_off(fresh_vars.len());
        let abstraction = InstanceAbstraction::for_nested_instances(
            &module.vars,
            &inst.substitutions,
            &scope_vars,
            outer,
            [&fresh_vars, &abstract_definitions, &twin_paths]
                .into_iter()
                .flatten()
                .cloned()
                .collect(),
        );
        let constants = inherited
            .iter()
            .filter(|(target, _)| !module.vars.contains(target))
            .cloned();
        let twin_inherited: Vec<(Arc<str>, Expr)> = fresh_vars
            .into_iter()
            .chain(constants)
            .chain(abstract_definitions)
            .collect();
        let twin_renamings: Vec<(Arc<str>, Expr)> =
            twin_inherited.iter().chain(&twin_paths).cloned().collect();
        (twin_renamings, twin_inherited, abstraction)
    });
    let inherited: Vec<(Arc<str>, Expr)> = inherited.into_iter().chain(own_definitions).collect();
    module
        .instances
        .iter()
        .filter(|nested| is_nested_instance(nested))
        .filter_map(|nested| {
            let inner = nested.alias.as_ref()?;
            let instanced = registry.get(&nested.module_name);
            let with_paths = |inherited: &[(Arc<str>, Expr)], paths: &[(Arc<str>, Expr)]| {
                [inherited, &enclosing_instances(paths, instanced)].concat()
            };
            let used = registry.nested_use(&inst.module_name, outer, inner);
            let direct = (!registry.hides_instance(&inst.module_name, inner))
                .then(|| nested_alias(outer, inner))
                .filter(|direct| *direct != used);
            let scoped = direct.into_iter().chain([used]).map(|alias| {
                scoped_instance(
                    InstanceDecl {
                        alias: Some(alias),
                        ..nested.clone()
                    },
                    &inst.params,
                    &renamings,
                    &with_paths(&inherited, &own_paths),
                    twins.as_ref().map(|(_, _, abstraction)| abstraction),
                )
            });
            let scoped: Vec<InstanceDecl> = scoped.collect();
            let twin = twins.as_ref().map(|(twin_renamings, twin_inherited, _)| {
                scoped_instance(
                    InstanceDecl {
                        alias: Some(twin_alias(outer, inner)),
                        ..nested.clone()
                    },
                    &inst.params,
                    twin_renamings,
                    &with_paths(twin_inherited, &twin_paths),
                    None,
                )
            });
            Some(scoped.into_iter().chain(twin))
        })
        .flatten()
        .collect()
}

/// Whether `alias` is an instance that the root module names, which `--check-refinement` can take:
/// not one in another instance nor that of a `LET`.
fn can_be_refined(alias: &str) -> bool {
    !alias.contains('!') && !crate::ast::is_let_instance_alias(alias)
}

/// A module as the instance `alias` has it.
struct Instanced<'a> {
    alias: &'a Arc<str>,
    module_name: &'a Arc<str>,
    module: &'a Spec,
    registry: &'a ModuleRegistry,
}

impl Instanced<'_> {
    /// What `starts` use that the module does not define: the names it declares, and the names and
    /// the operators of instances that it sees around it. A definition is followed, one of the
    /// module in `definitions`, one of its named instances with what the instance gives its names.
    /// Every other name, such as one of a standard module, reads nothing.
    fn uses(&self, starts: Vec<Use>, definitions: &DefinitionMap) -> BTreeSet<Use> {
        let mut pending = starts;
        let mut seen = BTreeSet::new();
        let mut open = BTreeSet::new();
        while let Some(used) = pending.pop() {
            if !seen.insert(used.clone()) {
                continue;
            }
            let Some(path) = &used.instance else {
                if let Some((params, body)) = definitions.get(&used.name) {
                    pending.extend(crate::eval::free_uses(body, params));
                } else if self.module.vars.contains(&used.name)
                    || self.module.constants.contains(&used.name)
                    || self.registry.is_replacement(&used.name)
                {
                    open.insert(used);
                }
                continue;
            };
            if let Some((inst, head)) = self.instance(path) {
                let through = self.uses_through(inst, head, path, &used.name);
                let is_bound = |by: &Use| by.instance.is_none() && used.bound.contains(&by.name);
                pending.extend(through.into_iter().filter(|by| !is_bound(by)));
            } else if self.module.nested.is_some() {
                open.insert(used);
            }
        }
        open
    }

    /// What the operator `name` that the module reaches by `path`, which starts from its instance
    /// `inst` under `head`, uses in the module: for each name that the instanced module declares
    /// and the operator uses, what the `WITH` gives it, or the same name.
    fn uses_through(
        &self,
        inst: &InstanceDecl,
        head: &Arc<str>,
        path: &Arc<str>,
        name: &Arc<str>,
    ) -> BTreeSet<Use> {
        let registry = self.registry;
        let Some(module) = registry.get(&inst.module_name) else {
            return BTreeSet::new();
        };
        let alias = registry.nested_use(self.module_name, self.alias, head);
        let instanced = Instanced {
            alias: &alias,
            module_name: &inst.module_name,
            module,
            registry,
        };
        let definitions = registry.definitions_shown(&inst.module_name, module, &alias);
        let start = Use {
            instance: path[head.len()..].strip_prefix('!').map(Arc::from),
            ..Use::of_name(name, false)
        };
        let used = instanced.uses(vec![start], &definitions);
        used.iter()
            .map(|used| substitute_expr(&used.expr(), &inst.substitutions))
            .flat_map(|given| crate::eval::free_uses(&given, &inst.params))
            .collect()
    }

    /// The named instance of the module that `path` starts from, with its alias, which can be a
    /// path itself when an unnamed instance brings it in.
    fn instance(&self, path: &str) -> Option<(&InstanceDecl, &Arc<str>)> {
        let own = self.module.instances.iter();
        own.filter_map(|inst| Some((inst, inst.alias.as_ref()?)))
            .filter(|(_, alias)| {
                let rest = path.strip_prefix(&***alias);
                rest.is_some_and(|rest| rest.is_empty() || rest.starts_with('!'))
            })
            .max_by_key(|(_, alias)| alias.len())
    }
}

pub fn resolve_instances(
    spec: &Spec,
    registry: &ModuleRegistry,
) -> std::result::Result<InstanceResolution, ModuleError> {
    resolve_instance_list(
        &spec.instances,
        &spec.vars,
        registry,
        &InstanceInterfaces::new(),
    )
}

/// [`resolve_instances`] for `instances`, which may include the ones
/// [`declared_instances`] finds in instanced modules. A substitution applies
/// only to a name the module declares, and the named instances a module
/// declares are renamed in its definitions to the aliases they resolve under.
/// The `WITH` expressions are those of the root module, whose variables are
/// `root_vars`. A named instance shows the definitions its module exports, and
/// the infix operators of the standard modules `interfaces` says it imports that
/// it does not define.
pub fn resolve_instance_list(
    instances: &[InstanceDecl],
    root_vars: &[Arc<str>],
    registry: &ModuleRegistry,
    interfaces: &InstanceInterfaces,
) -> std::result::Result<InstanceResolution, ModuleError> {
    let mut resolved = BTreeMap::new();
    let mut parameterized = BTreeMap::new();
    let mut abstract_states = BTreeMap::new();
    let no_interface = InstanceInterface::default();

    for inst in instances {
        let alias = match &inst.alias {
            Some(a) => a.clone(),
            None => inst.module_name.clone(),
        };
        let interface = match inst.alias {
            Some(_) => interfaces.get(&inst.module_name).unwrap_or(&no_interface),
            None => &no_interface,
        };

        if inst.alias.is_some()
            && crate::stdlib::is_stdlib_module(&inst.module_name)
            && registry.get(&inst.module_name).is_none()
        {
            let has_params = !inst.params.is_empty();
            let standard = standard_definitions(
                &interface.standard_modules,
                &Definitions::new(),
                registry,
                |name| match has_params {
                    true => instance_key(&alias, &name),
                    false => name,
                },
            );
            if has_params {
                let instance = ParameterizedInstance {
                    params: inst.params.clone(),
                    module_defs: standard,
                    substitutions: Vec::new(),
                    abstraction: None,
                };
                parameterized.insert(alias, Arc::new(instance));
            } else {
                resolved.insert(alias, standard);
            }
        } else if let Some(module) = registry.get(&inst.module_name) {
            let hidden = match inst.alias {
                Some(_) => registry.hidden_definitions(&inst.module_name),
                None => BTreeSet::new(),
            };
            let (renames, twin_renames) = match &inst.alias {
                Some(outer) => {
                    let paths = nested_paths(
                        &module.instances,
                        &mut |name| registry.get(name).map(|loaded| loaded.instances.clone()),
                        &mut vec![inst.module_name.clone()],
                    );
                    (
                        path_renames(
                            &paths,
                            |head| Some(registry.nested_use(&inst.module_name, outer, head)),
                            &inst.params,
                        ),
                        path_renames(&paths, |head| Some(twin_alias(outer, head)), &inst.params),
                    )
                }
                None => (Vec::new(), Vec::new()),
            };
            let definitions = match inst.alias {
                Some(_) => registry.definitions_shown(&inst.module_name, module, &alias),
                None => module.definitions.clone(),
            };
            if inst.params.is_empty() {
                let mut substitutions =
                    declared_substitutions(&inst.substitutions, &declared_names(module));
                substitutions.extend(renames);
                let mut scoped = scope_definitions(
                    &alias,
                    &inst.module_name,
                    &definitions,
                    &declared_names(module),
                    &hidden,
                );
                for name in &hidden {
                    let shown = shown_name(&inst.module_name, name, &hidden);
                    if let Some(definition) = scoped.get(&instance_key(&alias, &shown)).cloned() {
                        scoped.insert(shown, definition);
                    }
                }
                let abstraction = definitions_abstraction(
                    module,
                    &substitutions,
                    root_vars,
                    &alias,
                    &scoped,
                    twin_renames,
                );
                let own_choices = match () {
                    () if crate::ast::is_let_instance_alias(&alias) => Some(crate::ast::EACH_USE),
                    () if !registry.has_random_choice() => None,
                    () => Some(Expr::Lit(crate::ast::Value::Str(alias.clone()))),
                };
                if can_be_refined(&alias) {
                    let instanced = Instanced {
                        alias: &alias,
                        module_name: &inst.module_name,
                        module,
                        registry,
                    };
                    let predicates = crate::refinement::abstract_predicates(&scoped);
                    let starts = predicates.iter().map(|name| Use::of_name(name, false));
                    let used = instanced.uses(starts.collect(), &definitions);
                    let state = crate::refinement::abstract_state(module, used);
                    abstract_states.insert(alias.clone(), state);
                }
                substitutions
                    .extend(own_choices.map(|place| (crate::ast::INSTANCE_NAME.into(), place)));
                let mut substituted = apply_instance_substitutions(
                    &scoped,
                    &substitutions,
                    abstraction.as_ref(),
                    apply_shared_substitutions,
                );
                let standard = standard_definitions(
                    &interface.standard_modules,
                    &substituted,
                    registry,
                    |name| name,
                );
                substituted.extend(standard);
                resolved.insert(alias, substituted);
            } else {
                let mut module_defs: Definitions = scope_definitions(
                    &alias,
                    &inst.module_name,
                    &definitions,
                    &declared_names(module),
                    &hidden,
                )
                .into_iter()
                .filter(|(name, _)| !module.definitions.contains_key(name))
                .collect();
                let standard = standard_definitions(
                    &interface.standard_modules,
                    &module_defs,
                    registry,
                    |name| instance_key(&alias, &name),
                );
                module_defs.extend(standard);
                let declared = declared_names(module);
                let own_paths: BTreeSet<&Arc<str>> = renames.iter().map(|(path, _)| path).collect();
                let outer = inst.substitutions.iter().filter(|(target, with)| {
                    !own_paths.contains(target)
                        && (declared.contains(target)
                            || !matches!(with, Expr::Var(name) if crate::substitution::is_owned(name)))
                });
                let substitutions: Vec<(Arc<str>, Expr)> = outer.chain(&renames).cloned().collect();
                let (params, mut substitutions) = parameters_apart(
                    &inst.params,
                    &substitutions,
                    &declared_names(module),
                    &module_defs,
                );
                let scope_vars = instance_scope_vars(root_vars, &params);
                let abstraction = definitions_abstraction(
                    module,
                    &substitutions,
                    &scope_vars,
                    &alias,
                    &module_defs,
                    twin_renames,
                );
                if registry.has_random_choice() {
                    substitutions.push((crate::ast::INSTANCE_NAME.into(), crate::ast::EACH_USE));
                }
                parameterized.insert(
                    alias,
                    Arc::new(ParameterizedInstance {
                        params,
                        module_defs,
                        substitutions,
                        abstraction,
                    }),
                );
            }
        }
    }

    Ok((resolved, parameterized, abstract_states))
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
    fn registries_share_a_module_parse_until_the_file_changes() {
        let dir = std::env::temp_dir().join("tlc_test_shared_module_parse");
        std::fs::create_dir_all(&dir).expect("create dir");
        let module_path = dir.join("Shared.tla");
        let base = dir.join("base.tla");
        let first = "---- MODULE Shared ----\nFoo == 1\n====\n";
        std::fs::write(&module_path, first).expect("write module");
        let parses_of = |source: &str| {
            PARSED_SOURCES.with(|cache| {
                cache
                    .borrow()
                    .iter()
                    .filter(|entry| entry.source == source)
                    .count()
            })
        };

        let module_parses = SharedModuleParses::begin();
        for _ in 0..2 {
            let mut registry = ModuleRegistry::new();
            let loaded = registry.load("Shared", &base).expect("module loads");
            assert!(loaded.definitions.contains_key("Foo"));
        }
        assert_eq!(parses_of(first), 1);

        let edited = "---- MODULE Shared ----\nBar == 1\n====\n";
        std::fs::write(&module_path, edited).expect("rewrite module");
        let mut registry = ModuleRegistry::new();
        let loaded = registry.load("Shared", &base).expect("edited module loads");
        assert!(loaded.definitions.contains_key("Bar"));
        assert!(!loaded.definitions.contains_key("Foo"));
        assert_eq!(parses_of(edited), 1);
        drop(module_parses);

        std::fs::remove_dir_all(&dir).expect("remove dir");
    }

    fn kept_parses() -> usize {
        PARSED_SOURCES.with(|cache| cache.borrow().len())
    }

    #[test]
    fn a_check_parses_each_module_once_and_keeps_no_parse_after_it() {
        let dir = std::env::temp_dir().join("tlc_test_parses_of_one_check");
        std::fs::create_dir_all(&dir).expect("create dir");
        let modules = [
            (
                "A",
                "---- MODULE A ----\nEXTENDS Naturals, B\nLim == Base + 2\n====",
            ),
            (
                "B",
                "---- MODULE B ----\nEXTENDS Naturals\nBase == 1\nBOk(v) == v >= 0\n====",
            ),
            (
                "C",
                "---- MODULE C ----\nEXTENDS Naturals, B\nVARIABLE y\nCOk == y >= Base - 1\n====",
            ),
            (
                "D",
                "---- MODULE D ----\nEXTENDS Naturals, B\nVARIABLE z\nJ == INSTANCE E WITH w <- z\nDOk == z >= 0 /\\ J!EOk\n====",
            ),
            (
                "E",
                "---- MODULE E ----\nEXTENDS Naturals\nVARIABLE w\nEOk == w < 100\n====",
            ),
            (
                "Root",
                "---- MODULE Root ----\nEXTENDS Naturals, A\nVARIABLE x\nINSTANCE C WITH y <- x\nI == INSTANCE D WITH z <- x\nInit == x = 0\nNext == x < Lim /\\ x' = x + 1\nInv == /\\ x <= Lim /\\ BOk(x) /\\ COk /\\ I!DOk\n====",
            ),
        ];
        for (name, text) in modules {
            std::fs::write(dir.join(format!("{name}.tla")), text).expect("write module");
        }
        std::fs::write(
            dir.join("Root.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("write cfg");
        let root = dir.join("Root.tla");
        let check_root = || {
            let prepared = crate::load::prepare_from_path(&root, None, &[]).expect("spec prepares");
            crate::checker::check(&prepared.spec, &prepared.domains, &prepared.checker_config)
        };

        let parses_in_check = sharing_module_parses(|| {
            let result = check_root();
            assert!(
                matches!(result, crate::checker::CheckResult::Ok(_)),
                "the spec passes, got {result:?}"
            );
            kept_parses()
        });
        assert_eq!(parses_in_check, 5);
        assert_eq!(kept_parses(), 0);

        let result = check_root();
        assert!(matches!(result, crate::checker::CheckResult::Ok(_)));
        assert_eq!(kept_parses(), 0);

        std::fs::remove_dir_all(&dir).expect("remove dir");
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
            assume_sites: vec![],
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
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let mut registry = ModuleRegistry::new();
        registry.modules.insert(Arc::from("TestMod"), module_spec);

        let spec = Spec {
            vars: vec![var("x")],
            constants: vec![],
            extends: vec![],
            definitions: BTreeMap::new(),
            assumes: vec![],
            assume_sites: vec![],
            instances: vec![
                InstanceDecl {
                    alias: Some(Arc::from("S")),
                    params: vec![],
                    module_name: Arc::from("TestMod"),
                    substitutions: vec![(var("N"), lit_int(5))],
                    local: false,
                    site: (0, 0),
                },
                InstanceDecl {
                    alias: Some(Arc::from("P")),
                    params: vec![var("n")],
                    module_name: Arc::from("TestMod"),
                    substitutions: vec![(var("N"), var_expr("n"))],
                    local: false,
                    site: (0, 0),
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
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let (resolved, parameterized, abstract_states) =
            resolve_instances(&spec, &registry).unwrap();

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
            abstract_states.get(&Arc::from("S") as &Arc<str>),
            Some(&crate::refinement::AbstractState::default())
        );

        assert_eq!(parameterized.len(), 1);
        let p_inst = parameterized.get(&Arc::from("P") as &Arc<str>).unwrap();
        assert_eq!(p_inst.params, vec![var("n")]);
        assert_eq!(p_inst.substitutions.len(), 1);
    }
}
