# tla-checker Architecture

This document describes the internals of tla-checker (tla-rs), a TLA+ model checker written in Rust. For user-facing documentation see [README.md](README.md), [CLI_GUIDE.md](CLI_GUIDE.md) (every flag and cfg directive), [MCP.md](MCP.md) (the MCP server), [WASM.md](WASM.md) (the WebAssembly bindings) and [TLA_SUPPORT.md](TLA_SUPPORT.md) (language coverage).

## Overview

tla-checker is an explicit-state model checker. It parses a TLA+ module, computes every reachable state by breadth-first search, checks invariants and the safety parts of `PROPERTY` formulas on each state and transition, and, when liveness checking is enabled, searches the explored state graph for a fair behavior that violates a temporal property.

## Crate Structure

The package `tla-checker` builds one library and two binaries:

| Target | Path | Purpose |
|--------|------|---------|
| library `tla_checker` (`crate-type = ["rlib"]`) | `src/lib.rs` | Parser, evaluator, checker, MCP runner, demo tooling |
| binary `tla` (default) | `src/main.rs` | Command-line model checker |
| binary `tla-mcp` | `src/bin/tla_mcp.rs` | MCP server over stdio |

The WebAssembly build compiles the library as a `cdylib` for `wasm32-unknown-unknown` with the `wasm` feature (`cargo make wasm`, see `Makefile.toml`), then runs `wasm-bindgen --target web` into `pkg/`.

Cargo features:

| Feature | Effect |
|---------|--------|
| `wasm` | Enables `src/wasm.rs` (`wasm-bindgen` + `serde`) |
| `embed-wasm` | Embeds `pkg/tla_checker_bg.wasm` and `pkg/tla_checker.js` into the binary so `--explorable` HTML export works (`base64`) |
| `profiling` | Collects init/next-state timing in the evaluator and prints it after a check |
| `dhat` | Installs the `dhat` heap profiler as the global allocator in `tla` |

Modules that need a filesystem, a terminal or tokio (`demo`, `interactive`, `load`, `mcp`, `modules`) are compiled only when not targeting `wasm32`.

Release builds use `lto = "fat"`, `codegen-units = 1`, `strip = true`, `panic = "abort"`. A `profiling` profile inherits release with debug info and without LTO.

## Module Map

### Root modules (`src/`)

| File | Responsibility |
|------|----------------|
| `lib.rs` | Module declarations and re-exports |
| `main.rs` | `tla` CLI: argument parsing, mode dispatch, human/JSON output, exit codes |
| `bin/tla_mcp.rs` | `tla-mcp` binary: `rmcp` tool router over stdio, delegating to `mcp::runner` |
| `ast.rs` | Core types (`Value`, `Expr`, `Env`, `State`, `Spec`, …), `PROPERTY` classification (`classify_property`, `Normalizer`), temporal helpers (`collect_temporal`, `leads_to_form`, `without_fairness`) |
| `lexer.rs` | Tokenizer |
| `parser/` | Recursive-descent parser producing a `Spec` |
| `eval/` | Expression evaluation, initial-state and successor generation, `ENABLED` |
| `checker.rs` | `prepare_spec` (module loading, constants, ASSUME), BFS, safety checks, liveness orchestration, symmetry expansion for liveness, trace formatting, JSON result encoding |
| `config.rs` | TLC `.cfg` parser (`parse_cfg`) and `apply_config`, constant value parser (`parse_constant_value`) |
| `load.rs` | `prepare_from_path`: read + parse + EXTENDS merge + cfg discovery/application, used by the demo tooling, the presenter and integration tests |
| `modules.rs` | `ModuleRegistry` (loads `<Name>.tla` next to the spec, with cycle detection, else a standard module shipped as TLA+ text in `src/standard_modules/`: `TLCExt`, `Randomization`, `Json`, `Toolbox`, `Reals`, `RealTime`, or a CommunityModules module in `src/community_modules/`, else a module written after the root module in the spec's file), `resolve_instance_list`, `declared_instances`, `merge_extended_declarations` |
| `integer_set.rs` | `IntegerSet`: the exact unions, intersections and differences of `Nat`, `Int` and finite sets |
| `lazy_value.rs` | `LazySet` and `LazyFunction`: the other sets and functions built from an infinite set, held as their parts |
| `substitution.rs` | `substitute_expr` (capture-avoiding, renames bound variables via `fresh_name`) `apply_substitutions` for `INSTANCE ... WITH`, and `prime_distribute`, which pushes a prime into an expression for the parser and for a primed instance substitution |
| `standard_operators.rs` | What each infix operator of a standard module stands for, and what an instance of a standard module applies |
| `stdlib.rs` | Built-in sets `BOOLEAN` and `STRING`; recognizes `Naturals`, `Integers`, `Sequences`, `FiniteSets`, `TLC`, `Bags`, `Bits` as standard modules (their operators are `Expr` variants handled by the parser and evaluator), unless a file takes the place of one (`ModuleRegistry::is_standard`). `parser/standard_text.rs` compares the parsed definitions of such a file with those of the texts in `src/standard_modules/`, the names they bind replaced by numbers (`substitution::with_numbered_binders`): a file with the standard text, or that of the book "Specifying Systems" (`src/standard_modules/book/`), leaves the module native, and in any other the definitions that equal the standard ones, and use only standard operators and helpers, are left out and imported as a native part of the module (`stdlib::native_part`, which no message shows). So are the definitions of symbols that the parser cannot redefine, such as `+`, whatever their text; `WrittenNames::native_symbols` records those defined in another way for a warning. A standard text is read only for a module with its name |
| `level.rs` | `LevelAnalysis`: constant/state/action/temporal level of an expression, as SANY (`exact`) and as TLC's coarser bound (`bound`) |
| `liveness.rs` | `FairnessTable` (WF/SF enabledness and occurrence, Emerson–Lei `fair_components`, `witness_cycle`) and the legacy property-shape checks (`find_violation`) |
| `ltl.rs` | `ltl::Builder`: TLA+ temporal formula → negation-normal-form `Ltl` over an `AtomTable` |
| `tableau.rs` | Manna–Pnueli tableau construction (`tableau::build`) |
| `ltl_check.rs` | State × tableau product and the search for a fair accepting component (`compile`, `find_behavior`) |
| `scc.rs` | Iterative Tarjan SCC over any `LivenessGraph` |
| `shared_values.rs` | `StoredStates`, the states of a search with each collection stored once however many states hold it; the hasher of states and values, which remembers the hashes of the collections last asked for |
| `invariants.rs` | `Invariants`: checks the invariants on each state, with the values `conditions.rs` remembers |
| `conditions.rs` | `Conditions`: splits an invariant or a `CONSTRAINT` into its conjuncts, implications and `\A`s and remembers the value of each part for the values of the entries it reads, such as `pc[i]`; a part that mostly has new values stops remembering; the values for the invariants of a search, and those for its constraints, have at most 2^21 members together with what was read |
| `found_states.rs` | `FoundStates`, the states of a search by index, and `StateView`, the value of the cfg `VIEW` |
| `graph.rs` | `StateGraph` (states, edges with optional renamed target, parent pointers) and the `LivenessGraph` trait |
| `symmetry.rs` | `SymmetryConfig`: canonicalization, the permutation group (`group`), `permute`; the images of the values of the last states are remembered |
| `refinement.rs` | `--check-refinement`: checks `Spec => Alias!Spec` for a non-parameterized `INSTANCE` alias |
| `scenario.rs` | Scenario parsing (`step:` / `action:` lines) and replay against the spec |
| `export.rs` | Graphviz DOT export with modes `full`, `trace`, `clean` (default), `choices` |
| `trace_io.rs` | `Value`/`State` ↔ `serde_json::Value`, used for replay files and the WASM explorer |
| `intern.rs` | Thread-local interning of names and primed names (`primed_name`) |
| `diagnostic.rs` | `Diagnostic` (error/warning with span, label, note, help), plain and colored rendering, "did you mean" suggestions |
| `source.rs`, `span.rs` | Source text with line index; byte-offset `Span` and `Spanned<T>` |
| `wasm.rs` | `wasm-bindgen` bindings (feature `wasm`) |

### Parser (`src/parser/`)

| File | Responsibility |
|------|----------------|
| `mod.rs` | Entry points `parse`, `parse_with_warnings`, `parse_expr` |
| `lexing.rs` | `Parser` struct over the token stream, lookahead, name-detection rules for Init/Next/invariants |
| `spec.rs` | Module-level units: `MODULE`, `EXTENDS`, `VARIABLES`, `CONSTANTS`, `ASSUME`, definitions, `INSTANCE`, proofs (skipped) |
| `expr.rs` | Expression precedence chain, aligned `/\` / `\/` bullet lists |
| `primary.rs` | Primary expressions: literals, sets, functions, records, tuples, quantifiers, `LET`, `IF`, `CASE`, `UNCHANGED`, etc. |
| `subexpression.rs` | Subexpression names `Op!2`, `Op!<<`, `Q!(e)`, `Op!lab`: the operands SANY numbers are read from the tokens of the definition body selected from, and the selected part is parsed on its own; a name of a definition from another module (`Inv!2` of an extended `Inv`, `I!Op!1`) is a call of the definition `Spec::selections` requests, which that module's parse adds |
| `constant_level.rs` | Which definitions without arguments can be constants, so that their uses stay names instead of being inlined and the walker tells such a use from an equal formula. The walker decides about those that call an operator of an instance or a recursive one, which the parser does not know. A module whose definitions use names of a module it extends is parsed again knowing which of these are or can be constants (`modules::imported_constants`). Only in a specification with a `TLCSet`, `Print`, `PrintT` or `Assert` in one of its modules (`ast::SIDE_EFFECT_KEY`): the use and the formula do the same without one, and all are inlined |
| `error.rs` | `ParseError` with span, expected/found and help text |

### Evaluator (`src/eval/`)

| File | Responsibility |
|------|----------------|
| `mod.rs` | Public API re-exports; `Definitions`, `ParameterizedInstance` |
| `core.rs` | `eval`: the main expression dispatch, wrapped in `stacker::maybe_grow` |
| `walk.rs` | Default successor/initial-state engine: continuation-passing walk of `Init`/`Next` (a port of TLC's `getNextStates`); also the `ENABLED` walk |
| `enumerate.rs`, `candidates.rs`, `init.rs` | Legacy candidate-inference engine (selected with `TLA_ENGINE=inference`), dispatch to the walker, guard extraction for the interactive mode |
| `state.rs` | `next_states`, `next_states_with_guards`, `is_action_enabled`, `is_angle_action_enabled`, `angle_action_enabled_in` |
| `context.rs` | `eval_with_context` (evaluation with state variables in scope) |
| `constant_expressions.rs` | Values of costly expressions, kept from one use to the next, across states too: keyed by the expression's address, the values of the names it reads, state variables included (a collection by identity, not by its members), and the definitions it uses. One whose names change is made again and replaces the last; one whose names change more often than it is used is looked for among the last 2^16 such values, unless it is hardly ever found there. The values of the expressions the walker makes have a limit on their members together |
| `union_members.rs` | Membership in a `UNION` whose members are written as `[S -> T]`, `SUBSET S` or `[a : S]`, held by their parts instead of listed |
| `expansions.rs` | What the walker and the evaluator work out about each part of an action, an invariant or a `[][A]_v` property once for a run: whether it primes a variable, whether a `LET` in it binds what it may prime, its disjuncts, an operator's body with the arguments in place, the body of a `\A` for each element of the first set it has that is not empty, the definitions with those of an instance; keyed by the addresses of the part and of the definitions in scope, for at most 2^20 nodes together, 2^18 more for the copies of the bodies of `\A` with the members of their sets, and 2^18 more for the copies of a property quantified over a set, one for each element. The copies for a set whose elements are large next to the body are not kept |
| `once.rs` | Arguments that a call evaluates once: the walker writes an argument out for its parameter, so one that makes a random choice, runs a side effect or reads what one changes gets a place for its value, filled at the first use and given back when the call ends |
| `random_constants.rs` | The value of a definition that makes a random choice and reads no state (`Expr::RandomConstant`), the same at each evaluation: its choices are drawn from the seed, the name of the definition and the instance it is in |
| `recursive.rs` | Recursive function definitions, memoized through a thread-local stack of active functions; a constant function keeps its values between applications for the whole run at the points whose argument is a scalar, or a tuple or record of at most 8, and whose value holds at most 64 values (`KeptFunction`) |
| `global_state.rs` | Thread-locals: resolved and parameterized instances, TLCGet/TLCSet state, checker statistics, RNG seed, state variables in scope, enumeration caps, the deferred errors of operator arguments and `LET` definitions that failed (`with_deferred_errors`, raised by `core.rs` where the body reads them) |
| `combinatorics.rs` | Permutations, k-combinations, sub-bag enumeration, `SUBSET` with cardinality constraints |
| `helpers.rs` | Typed eval helpers, symbolic set membership (`in_set_symbolic`), nested function update |
| `ast_utils.rs` | AST queries (prime references, state references, action-name inference, disjunct collection) |
| `diagnostics.rs` | `explain_invariant_failure` |
| `error.rs` | `EvalError` |

### Interactive (`src/interactive/`)

| File | Responsibility |
|------|----------------|
| `mod.rs` | `run_interactive`, `run_interactive_replay` |
| `present.rs` | `run_presentation`: TUI presenter for demo manifests (`--present`) |
| `state.rs` | `ExplorerState`: current state, history, enabled actions, REPL input |
| `input.rs` | Key handling and app loops for explore and replay |
| `render.rs` | ratatui layout and rendering |
| `repl.rs` | Expression REPL and hypothesis testing against the current state |
| `serialize.rs` | Re-exports the `trace_io` JSON state conversion |

### Demo tooling (`src/demo/`)

| File | Responsibility |
|------|----------------|
| `manifest.rs` | `Manifest` (JSON or TOML): named `variants` (spec, cfg, constants) and ordered `beats` |
| `beat.rs` | `run_beat`: replays a beat's scenario or replay file per variant and evaluates its `expect` assertions |
| `doc.rs` | `render_doc`: Markdown walkthrough |
| `html.rs` | `render_html` (self-contained walkthrough, `templates/walkthrough.html`) and `render_explorable` (embeds the wasm engine, `templates/explorable.html`; requires `embed-wasm`) |

### MCP (`src/mcp/`)

| File | Responsibility |
|------|----------------|
| `mod.rs` | `SCHEMA_VERSION` (currently `"3"`) |
| `schema.rs` | `serde`/`schemars` input and output types for every tool |
| `runner.rs` | Synchronous tool implementations on top of the library |

## Data Flow

```
.tla ──▶ lexer ──▶ parser ──▶ Spec ──▶ merge_extended_declarations ──▶ apply_config (.cfg)
                                                                              │
                                                                              ▼
                       prepare_spec: stdlib, EXTENDS/INSTANCE modules, constants, ASSUME
                                                                              │
                                                                              ▼
            BFS: init_states ─▶ invariants / PROPERTY parts ─▶ next_states ─▶ dedup
                                                                              │
                                                     (liveness enabled)       ▼
                         StateGraph ─▶ FairnessTable ─▶ tableau product search or legacy checks
```

1. **Parse.** `parser::parse_with_warnings` builds a `Spec`. A definition whose body fails to parse is kept as `Expr::Unparsed` and reported as a warning; using it fails with the parse error.
2. **EXTENDS merge.** `modules::merge_extended_declarations` adds the variables, constants and definitions of extended user modules (transitively; the extending module's definitions win).
3. **Configuration.** The cfg (explicit `--config`, else `<Spec>.cfg` next to the spec) is parsed and applied. CLI constants override cfg constants. A cfg `Op <- Def` whose `Op` is not a declared constant replaces an operator: `config::override_operators` finds the module whose definition of `Op` the root sees (`modules::definition_home`) and parses the spec and its modules again (`parser::parse_with_overrides`, `ModuleRegistry::with_overrides`). The parser inlines operators as it reads them, so in each module that uses that definition it leaves `Op` uninlined and, once the module is parsed, renames its unbound uses to `Def` (`substitute_expr`); the module holding the definition also defines `Op` as `Def`. Each replacement (`parser::Override`) names the module holding the definition it replaces and the modules whose uses of `Op` reach that definition (`users`), so a module that sees another definition of `Op` keeps it. A cfg `Op <- [M] Def` or `Op = [M] value` (`TlcConfig::module_substitutions`, `module_constants`) replaces the definition `M` sees, as TLC replaces that definition's body: `modules::SpecModules::definition_chain` follows `EXTENDS` and unnamed `INSTANCE` from `M` (an `INSTANCE` with substitutions makes a copy the replacement of which reaches only the modules using the copy), and every module whose chain reaches the replaced definition uses `Def` (`config::add_module_scoped`; of several directives replacing the same definition, a `<-` wins over a `=`, then the one scoped to the module SANY processes last, a module after those it extends and instances (`SpecModules::rank`), then the last in the cfg; `parser::replacement_in` gives a module the nearest replaced copy it reaches, and the uses of a definition replaced both with and without a module see the latter, `parser::scoped_replacement_in` the former); a module holding such a copy, directly or through the copy another module holds (`Override::users`), points its merged copy at `Def` too (`modules::replace_held_copies`), so `I!Op` sees it. A `LET L == INSTANCE M` keeps the written `Op` for `L!Op`, as TLC makes it only at evaluation and records a scoped replacement on the definition's body (`modules::let_instance_body`: kept for an unscoped substitution, and for a scoped one when `Op` takes no arguments and is not a number or string literal; such a literal takes the value given to the definition of the module writing it (`SpecModules::literal_writer`), whatever copies of it the instanced module holds; an instance the `LET`-instanced module names inside it is resolved as any other, so a direct `L!J!Def` without arguments still shows a scoped replacement TLC keeps written, #558): `ModuleRegistry::record_written` keeps, per module, the replaced definitions parsed with only their uses replaced (`WrittenDefinitions`), and `resolve_instance_list` gives them to a `LET` instance alias (`ast::is_let_instance_alias`); any other named instance gets those only a substitution without a module replaces (with a scoped replacement of the same definition in their place), as TLC applies such a substitution to the names the root looks up, so `I!Op` keeps the written `Op` while `I!UsesOp` sees `Def`. A scoped value becomes the definition `Op$M$value`; a value for a built-in is ignored. A definition of the root that only a scoped substitution replaces keeps its written body for the cfg directives naming it (`config::restore_named_definitions`), with the uses inside it replaced; `Override::names_for_root` marks the replacements a directive naming `Op` means.
4. **Preparation.** `checker::prepare_spec` loads built-in modules, loads and resolves `EXTENDS`/`INSTANCE` modules from the spec's directory, evaluates cfg `Name <- Def` substitutions of constants, binds a substitution of a constant operator (`Spec::constant_operators`) as a definition of `Name` with the parameters and body of `Def` (same arity required), reports missing constants, and evaluates the `ASSUME`s, keeping their costly values from one to the next (`constant_expressions::keep_while_assuming`). Every caller passes the run's deadlock setting, which `TLCGet("config").deadlock` reports from then on.
5. **Search.** `checker::check` runs the BFS and, if needed, liveness checking, returning a `CheckResult`.

## Binary & CLI

`tla <spec.tla> [options]` has no subcommands; a first argument such as `check`, `run`, `verify`, `parse`, `lint` or `test` is rejected with a usage hint. The full flag list is in [CLI_GUIDE.md](CLI_GUIDE.md) and `tla --help`.

`main` parses arguments into a `CheckerConfig` plus mode flags, then dispatches in this order:

1. `--version` / `--help` print and exit.
2. `--present FILE` runs a demo manifest: with `--export-html` (optionally `--explorable`) or `--export-md` it writes a walkthrough, with `--validate` it prints a pass/fail report, otherwise it opens the TUI presenter. No spec argument is needed.
3. Otherwise the spec is parsed, extended modules merged and the cfg applied.
4. `--list-invariants` and `--validate` report on the prepared spec and exit.
5. `--scenario` replays a scenario; `--replay` and `--interactive` open the TUI.
6. `--sweep NAME=V1;V2;...` runs one check per value and prints a comparison table.
7. Otherwise one `check` runs, printed as text or, with `--json`, as `check_result_to_json`. A failure before that is a `Failure` that `run` returns, and `main` alone reports it, with `--json` as `error_to_json` too.

Environment variable `TLA_ENGINE=inference` selects the legacy candidate-inference successor engine instead of the walker.

Exit codes are TLC's (`exit_status.rs`: `CheckResult::exit_status`, `PrepareSpecError::exit_status`, `ConfigError::exit_status`; the README lists them): `0` when the check completes without violations (also when `--quick` stops at its state limit, and for successful validate/list/scenario/replay/present runs), `10` to `14` for a violation, `75`, `76` and `255` for evaluation errors, `150`/`151` for parse and cfg errors; `1` for an invalid command line, a state/depth limit reached outside quick mode, and failed scenario/sweep/replay/present runs.

## Core Types (`ast.rs`)

### Value

```rust
pub enum Value {
    Bool(bool),
    Int(i64),
    Str(Arc<str>),
    Model(Arc<str>),
    Set(Arc<BTreeSet<Value>>),
    Fn(Arc<BTreeMap<Value, Value>>),
    Record(Arc<BTreeMap<Arc<str>, Value>>),
    Tuple(Arc<Vec<Value>>),
    IntSet(IntDomain),
}
```

- Function values are canonicalized on construction: a map whose domain is `1..n` (including the empty map) becomes `Tuple`, one whose non-empty domain is all strings becomes `Record`, anything else stays `Fn`. A record, a sequence and the same function written with `:>`/`@@` are therefore one value, and the derived `Eq`/`Ord`/`Hash` used for deduplication are correct by construction.
- `Model` values are distinct from strings: model value `n1` never equals `"n1"`. One whose name is a character, an underscore and more (`p_1`) has a type, `Kind::TypedModel`, and compares only with model values of that type or of none.
- `IntSet(IntDomain)` is `Nat`, `Int` or `STRING`. Enumerating one is an error.
- `InfiniteSet(IntegerSet)` is an infinite union, intersection or difference of `Nat`, `Int` and finite sets (`Nat \ {0}`, `Int \ Nat`, `Nat \cup {NoVal}`), held exactly by `integer_set.rs`, whose operations return the canonical value: a finite result is a `Set`, and `Nat \cup (Int \ Nat)` is `IntSet(Int)`.
- `LazySet` and `LazyFn` hold the parts of any other set built from an infinite set, such as `{n \in Nat : P}`, and of a function over one (see Evaluator).
- Collections are behind `Arc`, so cloning a value is cheap.

### Expr

`Expr` has about 110 variants. Groups:

- Literals and names: `Lit`, `Var`, `Prime`, `OldValue` (`@`), `Unparsed` (a definition that did not parse).
- Logic, comparison and arithmetic: `And`, `Or`, `Not`, `Implies`, `Equiv`, `Eq`, `Neq`, `Lt`/`Le`/`Gt`/`Ge`, `In`, `NotIn`, `Add`, `Sub`, `Mul`, `Div`, `Mod`, `Exp`, `Neg`, `BitwiseAnd`.
- Sets: `SetEnum`, `SetRange`, `SetFilter`, `SetMap`, `Union`, `Intersect`, `SetMinus`, `Cartesian`, `Subset`, `Powerset`, `BigUnion`, `Cardinality`, `IsFiniteSet`.
- Binders: `Exists`, `Forall`, `Choose`, `ChooseUnbounded`, `Let`, `Lambda`.
- Functions, records, tuples: `FnApp`, `FnDef`, `FnCall` (operator application), `FnMerge` (`@@`), `SingleFn` (`:>`), `Except`, `Domain`, `FunctionSet`, `RecordLit`, `RecordSet`, `RecordAccess`, `TupleLit`, `TupleAccess`, `CustomOp` (predefined backslash infix operators such as `\prec` or `\oplus`, and the symbol operators a module may define such as `**`, including user definitions of them at top level or in a `LET`). The name of an infix operator is its `ast::infix_key`, `\o` for `\o` and `\++` for `++`, from the lexer on, in definitions, constants, parameters and calls alike, so it is never the identifier `o`; `ast::name_shown` gives it back as written.
- Sequences, Bags and TLC module operators (`Len`, `Append`, `SubSeq`, `SelectSeq`, `SeqSet`, `BagAdd`, `SubBag`, …, `Print`, `Assert`, `Permutations`, `SortSeq`, `RandomElement`, `TLCGet`, `TLCSet`, `TLCEval`, `Any`, …) are dedicated variants.
- Relations: `TransitiveClosure` (`^+`), `ReflexiveTransitiveClosure` (`^*`), `ActionCompose` (`\cdot`).
- Control: `If`, `Case`, `Unchanged`, `LabeledAction`.
- Temporal: `Always`, `Eventually`, `LeadsTo`, `WeakFairness`, `StrongFairness`, `BoxAction` (`[A]_v`), `DiamondAction` (`<<A>>_v`), `EnabledOp`.
- Modules: `QualifiedCall` (`I!Op(args)`, including parameterized `I(x)!Op`).

### Env and State

```rust
pub struct Env { entries: Vec<(Arc<str>, Value)>, signatures: Vec<u64> }
pub struct State { pub values: Vec<Value> }
```

`Env` is a small association list; a lookup compares the `Arc` pointers of the latest names, then the signatures of all (`intern::signature`: the length and both ends of a name), and only then the texts of those with the same one. The variables of a state are read and bound in turn, each looked for first next to the one before (`values_of`, `bind_each`). `State` holds one value per entry of `spec.vars`, in order.

### Spec

`Spec` holds the module's `vars`, `constants`, `extends`, `definitions` (`DefinitionMap = BTreeMap<name, (params, Arc<Expr>)>`), `assumes`, `instances` (`InstanceDecl`: alias, params, module, `WITH` substitutions), `init` and `next` (both `Option<Expr>`, so library modules parse), `invariants` with parallel `invariant_names`, `fairness`, `quantified_fairness`, `liveness_properties` (`LivenessProperty { name, formula, from_specification }`), `safety_properties` (`SafetyProperty::Init` / `SafetyProperty::Action`), `temporal_assumptions` (non-fairness conjuncts of the cfg `SPECIFICATION`, or without one those of a `*Spec` that hold fairness), `constant_substitutions` (cfg `Name <- Def` for constants), `constant_operators` (the constants declared with parameters and their arities, kept through `EXTENDS`) and `operator_overrides` (cfg `Op <- Def`, `Op <- [M] Def` and `Op = [M] value` for operators, one `parser::Override` per definition replaced).

Other types in `ast.rs`: `Transition { state, action }`, `FairnessConstraint::{Weak, Strong}(subscript, action)`, `PropertyPart`, `Classification`, and the guard/diagnostic records used by the interactive mode and invariant explanations (`GuardEval`, `TransitionWithGuards`, `VarChange`, `SubExprEval`, `InvariantViolationInfo`).

## Lexer

`lexer.rs` turns source into tokens with spans. It handles decimal, `\b` binary, `\o` octal and `\h` hexadecimal integers, string escapes, line (`\*`) and block (`(* *)`) comments, separator lines (`----`, `====`), ASCII operators and their word-form aliases (`\land`, `\lor`, `\lnot`, …), and the TLA+ keywords. The operators of the standard modules (`Len`, `Cardinality`, `TLCGet`, …) are keywords for it too; `parser/standard_names.rs` makes them identifiers after `!`, in each module that defines, declares or binds the name, and in one that imports a definition of it (`modules::redefinable_names`). SANY refuses such a module when the standard operator is visible there as well, unless the name is only a parameter or a bound name above an unnamed `INSTANCE` that brings the operator in; below that `INSTANCE` it is the operator. `Q!Len(s)`, with `Q` an instance of a standard module that the module itself declares, is parsed as the operator (`standard_operators::standard_application`); other uses, and those of an operator that the cfg replaces, stay a call of the instance, whose definitions `standard_definitions` gives.

## Parser

A recursive-descent parser. Expression precedence, lowest to highest (`parser/expr.rs`):

1. `=>`, then `<=>` and `~>`
2. infix `/\` and `\/`, equal in rank: mixing them is a precedence conflict
3. `\cdot`
4. relations (`parse_comparison`): `=`, `#`, `<`, `<=`, `>`, `>=`, `\in`, `\notin`, `\subseteq`, …, and user-defined relations such as `\prec`
5. terms (`parse_term`): every infix operator from `@@` to `^`, built-in or user-defined, nested by its SANY precedence range from `parser/precedence.rs` (an operand of `P` takes `Q` only when `P`'s range lies below `Q`'s, so `..` binds tighter than `\cup` and `*` tighter than `%`); a combination SANY rejects is a precedence conflict reported by the operator segment. A term's operands (`parse_term_operand`) include the prefix `-`, `DOMAIN`, `SUBSET` and `UNION`, which take only the infix operators above their own SANY range (`-a * b` is `-(a * b)`; `SUBSET` and `UNION` are 8-8 and `DOMAIN` 9-9, as in SANY since tlaplus/tlaplus#892, so `SUBSET S \X T` is `SUBSET (S \X T)`)
6. other prefix operators: `~`, `ENABLED`, `[]`, `<>`, …
7. postfix: `'`, `[...]`, `.field`, `^+`, `^*`, `!`

A `/\` or `\/` where an operand starts is the first bullet of a junction list (`parse_junction_list`), which is itself an operand. `\land` and `\lor` have their own tokens, `Token::Land` and `Token::Lor`, since SANY reads them as infix operators only. As in SANY, brackets do not change this: `list_col_stack` holds the bullet columns of the lists being parsed, `peek_operator` offers no operator at or left of the innermost one, so that operator applies to the whole list, and `parse_bullet_item` rejects an item with a token at or left of its bullet. Columns count a tab as advancing to the next multiple of 8 (`Source::layout_column`).

Spec-level detection in `parser/spec.rs` and `parser/lexing.rs`:

- A zero-parameter definition named `Init` or `Next`, or a module prefix plus that name (an all-uppercase prefix such as `TPInit`, or one ending in `_` such as `M_Next`), becomes `spec.init` / `spec.next`.
- A zero-parameter definition whose name starts with `Inv`, `TypeOK` or `NotSolved`, or is a module prefix followed by `Inv`/`TypeOK`, becomes an invariant. A cfg `INVARIANT` section replaces this list; without one, a definition that another cfg directive names is left out of it (`config::leave_out_invariants`).
- The names of the zero-parameter definitions that end in `Spec` are recorded in `Spec::specification_names`. Which of them, if any, gives the run its fairness and properties is described under [cfg handling](#cfg-handling-configrs).
- Proof steps (`THEOREM`, `LEMMA`, `BY`, `QED`, …) are skipped.

## Evaluator

`eval(expr, env, defs) -> Result<Value, EvalError>`. Notable behavior:

- `/\` and `\/` short-circuit; quantifiers stop at the first witness or counterexample.
- `\div` and `%` use floored division (the result of `%` has the sign of the divisor).
- `Nat` and `Int` are infinite values, and so is any set built from one. A union, intersection or difference with finite sets is an exact `IntegerSet`. Any other operator whose operand is not a list of elements gives a `Value::LazySet` (a filter, map, product, function set, record set, `SUBSET`, `Seq`, union, intersection, difference or `UNION`), and a function over such a set is a `Value::LazyFn`. A function set of more than 2^24 functions is a `LazySet` too. Both hold the values they are built from and, for an expression with a bound name, a `Closure`: the expression with the values and definitions it reads (`ast_utils::names_read`). They can be bound, held in a tuple, a constant or a `TLCSet` register, and passed on like other values.
- `eval::infinite_sets` answers membership, inclusion, equality, `Cardinality` and `IsFiniteSet` of these values from their parts, or raises an `EvalError::Undecided` that names the infinite set. `infinite_sets::elements` is the one function that lists the elements of a set held by its parts: all of them for a quantifier, `CHOOSE` or assignment (`eval_elements`, an error for an infinite set), or some of them, the integers from -100 to 100, to find one whose presence settles a question (`Listing::Witnesses`). Everything else that needs elements calls `eval_set`, an error for a set that is not a list of them. When the inference engine is refused the elements of a set while it collects candidate values, it leaves the action or `Init` to the walker (`ast_utils::needs_walk_in_order`), which knows whether the conjuncts before gave the variable its value.
- `==` and the order of `Value` cannot decide whether two lazy values with different parts are the same set. They note such a comparison (`lazy_value::take_undecided`), wherever it is made (also in a `BTreeSet`), and `eval` turns the note into an error, so code that forgets to ask `infinite_sets` first fails instead of answering. States are told apart by their values, so a variable or `VIEW` that holds a lazy value is an error (`infinite_sets::state_value`).
- Membership in `SUBSET S`, `[S -> T]`, `Seq(S)`, record sets and set operations over them is decided symbolically without enumerating the set (`helpers::in_set_symbolic`).
- `SUBSET`, `Permutations` and `SubBag` refuse to enumerate past configurable caps (`--max-powerset`, `--max-permutations`, `--max-subbag`).
- An unbounded `CHOOSE` (`CHOOSE x : P`) is an error, as in TLC. A definition such as `NoVal == CHOOSE v : v \notin S` is replaced in the cfg by a model value (`CONSTANT NoVal = NoVal`).
- Recursive functions (`f[x \in S] == ...`) are evaluated over their whole domain with memoization; the function being defined is found through a thread-local stack of active definitions.
- `eval` grows the stack on demand (`stacker`, 512 KiB red zone, 8 MiB segments) so deeply nested specs do not overflow.

### Successor generation

The default engine (`eval/walk.rs`) walks `Next` over one partial successor, in source order as TLC does: `x' = e` binds `x'` at the conjunct that assigns it (`I!Op' = e` or `Op' = e` binds `x'` when the definition `Op` without parameters stands for the variable `x` after substitution, through nested instance operators and `LET` bodies, each name resolved in its scope: `LET` bindings, then the instance's or the root's definitions, never a name a quantifier binds in the same definition body; the shadow journal marks where a called definition's body starts (`in_call`), so a name bound in the caller is out of the callee's scope unless an argument carries it; as TLC's `getPrimedVar` follows it), `x' \in S` (and `x' \subseteq S`, as `x' \in SUBSET S`), `\/`, `\E`, `IF` and `CASE` branch, and a successor is emitted once the relation is discharged with every variable assigned. `x'[k] = e` before `x'` has a value is kept as a condition on it (`RequiredPart`) and is an error if none follows. A variable left unassigned is an error unless `--allow-unassigned-stutter` is given. The same machine with bare (unprimed) variables generates initial states from `Init`. A `\/`, `\E` or `\A` reached with every variable assigned, and in `Next` one without primes, is evaluated instead of walked, in `Next` unless it or what follows runs a side effect or it can name the action. A `\A` of `Init` that reads only variables with a value (`assigns_nothing`) is walked element by element, and the rest of `Init` once, not once for each way it holds, unless `Init` has a side effect or a value that depends on the run (`RandomElement`, `TLCGet`; `Universals`), or the `\A` is made anew for each state, as in an instance with parameters, a recursive operator or another `\A` that assigns; every disjunct is still evaluated, so an error in one is reported as in TLC. Each `Transition` carries the name of the action (disjunct, operator or label) that produced it.

The legacy engine (`enumerate.rs`, `candidates.rs`, and `init.rs` for `Init`) infers candidate values per primed variable and filters the product. It is selected only with `TLA_ENGINE=inference`. A candidate source is `x' = e`, `x' \in S` or `x' \subseteq S`, where the primed target is resolved as the walker resolves it (`walk::primed_variable`): `I!Op' = e` and `Op' = e` give candidates of the variable the definition `Op` stands for (#268). While inferring, an evaluation error only means an expression gives no candidate, except in an expression TLC evaluates on its way (*reached*: through conjuncts that hold, the `IF`/`CASE` branch and, in `Next`, the `=>` consequent their guards select, every disjunct and `\E` witness) that reads no variable not yet assigned: the value of `x' = e` (`x = e` in `Init`). That error is the spec's own and sends the predicate to the walker, which reports it when it reaches it (#236, #297). Inference runs as without the check: the error is kept pending and inference goes on, and the guards above it, taken to hold until then, are evaluated only to keep or drop it, not when they prime a variable or use `TLCSet`, `Print`, `PrintT` or a run-dependent built-in (`ast_utils::evaluation_is_observable`). So no expression, in a guard or behind one, is evaluated more often, except the `e` of an `x' = e` beside a subset relation, which decides whether the subsets are listed. Inference of `Init`, and of each `Next` relation, runs with side effects undone (`global_state::without_effects`): `Print` and `PrintT` print nothing, and the `TLCSet` values and the random seed are put back afterwards. Since inference skips conjuncts and checks each candidate combination against the whole predicate, it cannot run side effects as TLC does: when the run reached `TLCSet`, `RandomElement`, `Print` or `PrintT`, or read a `TLCSet` value (`TLCGet(i)`) of a predicate that calls `TLCSet` (`ast_utils::needs_walk_in_order`), its result is dropped and the walker evaluates the predicate (#288). The same holds when it was refused the elements of an infinite set, or when a conjunct with a primed variable comes before a FALSE one in a specification whose `Init` or next-state relation names such a set anywhere (`ast_utils::names_infinite_set`, asked once per run), since only the walker knows whether TLC reaches the set (#430). A `Next` relation sent to the walker is remembered (`walked_in_order`, one entry, cleared by `init_states`), so later states go to the walker directly. An error of inference is not reported itself: inference looks at the values of all successors before it produces one, so the walker evaluates the predicate from the start and gives the states before the error. An error behind a conjunct whose truth is not known yet is kept too, for the walker to judge. An engine's result is `Generated`, the states found and the error that ended the generation: the checker runs its checks on the states first and reports the error only when none of them ends the run, as TLC, which checks a state when it is generated (#808, #813). For `Init`, `Collector::collect` also tells whether the values it found for a variable are all it can have (`Coverage`): a disjunction, `\E`, `IF` or `CASE` needs that of each case, a conjunction of one conjunct. `InitSearch` assigns the first variable, in declaration order, for which this holds, and evaluates conditions to rule cases out only when it holds for none. When it still holds for none, inference is dropped and the walker evaluates `Init`, so a value inference cannot find is found there or reported, never left out (#776). In debug builds every successor from either engine is re-checked against `Next`.

### ENABLED

`ENABLED A` is evaluated wherever the state variables are in scope (the checker sets them with `with_state_vars`): in invariants, properties, liveness atoms, and `Next` itself. It reads the current state from the environment and searches for a successor of `A` with the selected successor engine, stopping at the first witness. `ENABLED <<A>>_v` (`is_angle_action_enabled`) also requires `v` to change; `v` is evaluated on the partial successor, so `A` may leave variables outside `v` unassigned.

### Errors

`EvalError` variants: `UndefinedVar`, `TypeMismatch`, `DivisionByZero`, `EmptyChoose`, `DomainError`, `NotEnumerable`, each with an optional span. `checker::eval_error_to_diagnostic` converts them for display, with suggestions for misspelled names.

## Model Checker (`checker.rs`)

### Configuration and results

`CheckerConfig` carries limits (`max_states` and `max_depth`, `None` for no limit; `CheckerConfig::default` sets 1,000,000 and 100, which the WebAssembly API and library callers keep, the `tla` CLI sets neither unless `--max-states`, `--max-depth` or `--quick` is given, and the MCP `check_spec` takes both from its required inputs; optional `max_seconds`), symmetry constants, deadlock and liveness switches, `liveness_engine` (`Tableau` default, `Legacy`), output options (verbosity, JSON, DOT path/mode, trace JSON path), `continue_on_violation`, `count_properties`, cfg `CONSTRAINT`s (`state_constraints`) and `VIEW`, enumeration caps, `check_refinement`, and the names of cfg `PROPERTY` definitions.

`CheckResult` variants: `Ok`, `InvariantViolation`, `PropertyViolation` (kind `Init` or `Action`), `RefinementViolation`, `LivenessViolation`, `Deadlock`, `PostconditionFailure`, `InitError`, `NextError`, `InvariantError`, `LivenessError`, `MaxStatesExceeded`, `MaxDepthExceeded`, `MaxTimeExceeded`, `NoInitialStates`, `PrepareError` (`PrepareSpecError`: module load/parse, missing constants, ASSUME failure, non-model-value symmetry set, refinement config, untranslatable liveness property, bad constant substitution, no initial predicate (`MissingInit`), and a condition that TLC evaluates once as a constant and finds not TRUE (`FalseConstant`): a conjunct of the `SPECIFICATION`, or a condition of a module without variables, and a postcondition that is a constant (`ConstantPostcondition`)).

`CheckStats` records states explored, transitions (also per action), maximum depth, elapsed time, violations per invariant and per property with up to 10 traces each (`--continue`), `--count-satisfying` statistics with per-depth breakdowns (`InitError`, `NextError`, `SuccessorError` and `InvariantError` carry it too, for the violations `--continue` recorded and the definitions counted before the error), the checked `PROPERTY` names, and the DOT graph when requested as a string.

### BFS

A simplified outline of `check_with_state_vars`:

```
prepare_spec; build SymmetryConfig; resolve refinement alias
build tableau formulas for liveness properties (tableau engine), failing early
for s in init_states(Init):
    check SafetyProperty::Init predicates and refinement Init
    if s violates CONSTRAINT: check invariants on s, do not explore
    insert canonical(s) (keyed by VIEW if any); enqueue
while (idx, depth) = queue.pop_front():
    stop on max_states / max_depth / max_seconds
    check invariants (record or stop) and count properties
    successors = next_states(Next, state)
    no successors and deadlock not allowed -> Deadlock
    for t in successors:
        check [][A]_v action properties on (state, t)
        t outside CONSTRAINT: check invariants on t, remember t for fairness, skip
        check refinement step
        insert canonical(t); record edge (and the renamed target if canonicalization changed it)
        new -> record parent and action, enqueue at depth + 1
run liveness checking if enabled and there is fairness or a liveness property
```

States live in `FoundStates` (O(1) dedup, stable indices, equal collections stored once); parents and the action that first reached each state are parallel vectors used to reconstruct the shortest trace. When `Next`, a constraint, the `VIEW`, an invariant or a property reads or changes something that can differ between two states one step generates (`ast_utils::varies_within_step`, `evaluation_is_observable`), `GeneratedChecks` checks each successor as it is generated, in TLC's order: the constraints, the `VIEW`, the invariants, the properties. The loop above then uses what it found (`Emission`). Edges are collected only when liveness checking or DOT export needs them. Progress goes to stderr at 1, 10 and 100 states and then at a multiple of 1000, at most once a second.

### cfg handling (`config.rs`)

`parse_cfg` reads `INIT`, `NEXT`, `SPECIFICATION`, `CONSTANT(S)` (values or `Name <- Def`, also scoped to a module: `Name <- [M] Def`, `Name = [M] value`), `INVARIANT(S)`, `PROPERTY`/`PROPERTIES`, `SYMMETRY`, `VIEW`, `CONSTRAINT(S)`, `ACTION_CONSTRAINT(S)`, `CHECK_DEADLOCK`, `SYMBOLIC_INTEGERS`, `ALIAS`, `_RL_REWARD`, `POSTCONDITION(S)`. `apply_config` applies them; `ALIAS` and `_RL_REWARD` produce a "not yet supported" warning, and `_POSSIBLE` and `_PERIODIC` are errors, since they can change the verdict. The `POSTCONDITION`s (`CheckerConfig::postconditions`) are evaluated by `checker::check_postconditions` on the result of the search: the first that fails is `CheckResult::PostconditionFailure`, or `CheckStats::postcondition_failure` when the search found a violation. An `ACTION_CONSTRAINT` (`CheckerConfig::action_constraints`) is evaluated on each transition, the successor bound to the primed names; a successor it falsifies is handled as one outside a `CONSTRAINT`: checked against invariants, not explored, counted for `WF`/`SF` enabledness only.

- `SPECIFICATION` must have the form `Init /\ [][Next]_v /\ ...` with exactly one `[][Next]_v`. Operators, `LET`s and instance operators with temporal bodies are inlined first (`ast::inline_temporal_definitions`), a recursive one once, its calls of itself left as calls. `ast::specification_conjuncts` then puts each conjunct in one place: the initial predicate, the next-state relation, the fairness (`WF`/`SF`, also under `\A` and `[]`), or, whole, `temporal_assumptions`, a disjunction of `WF`s included. Once the constants are known, `checker::behavior_assumptions` expands the assumptions (`ast::expand_temporal_recursion`: a constant `IF` becomes the branch it selects, a quantifier around a recursive call its instances, a constant argument its value, within `MAX_RECURSION_DEPTH` and `MAX_EXPANDED_NODES`) and moves the fairness among them to the fairness conditions; `checker::tableau_properties` expands the properties the same way. This happens only when a liveness property is checked (`checker::needs_liveness_check`), and an assumption that cannot be translated is then an error under both engines. An operator a `LET` declares is expanded as a definition is: `ast::Normalizer` looks a name up in one scope, the definitions and the operators of the enclosing `LET`s. In the formula and in every body put in place of a call, each binder, parameter and `LET` operator first gets a name of its own, the written one and the number of binders around it (`substitution::with_distinct_binders`), so none captures what an argument or a `LET` operator reads. `substitution::with_written_binders` puts the written names back in the result wherever that captures nothing, and a conjunct in which nothing is expanded stays as written, so the actions of the next-state relation keep their names. Elsewhere the parser does the same to a call it inlines with an operator argument, and to that argument (`Parser::with_own_names`, numbered through the module): such an argument can bring a call of a `LET` operator into the body, and the evaluator looks up what that operator reads where it is called. In every other call a substitution renames a binder only when a replacement names it. `ast::written_name` gives the written name back for messages and action names. The set of a quantifier around a temporal formula is evaluated with the constants only (`eval::eval_constant_domain`), and one that needs a state variable is an error. Without a cfg that defines the behavior, the parser records the names of the `*Spec` definitions (`Spec::specification_names`), and `config::read_module_specifications` takes the behavior from one of them once the modules are merged, when liveness is checked. A definition the cfg lists under `PROPERTY`, `Spec` included, is checked and never the behavior. Of the others it is `Spec`, whatever its body is, or else the only one with a temporal formula, not counting one that is only an operator of an instance, also through other names, and counting several with the same temporal conjuncts as one. With several that differ and no `Spec`, none is the behavior. `ast::temporal_conjuncts` splits its body, also under `[]` and `\A`; a conjunct that holds fairness (`ast::holds_fairness`) without being only that is an assumption, and the others are properties. A warning names the definitions left out. The tableau engine conjoins the assumptions with each property's negation, so only behaviors satisfying them are searched; the legacy engine applies only the fairness among them, warns when there is more (`ast::becomes_fairness`), reports one it could not have translated (`checker::translate_assumptions`), and refuses the spec when one of them is the expanded fairness of an instance (it contains `Expr::InstanceEnabled`), which it cannot apply.
- `PROPERTY` conjuncts are classified by `ast::classify_property`, mirroring TLC's `processConfigProps`: a state predicate is checked on initial states (`SafetyProperty::Init`), `[]P` with `P` at most state level becomes an invariant named after the property, `[][A]_v` is checked on every transition that changes `v` (`SafetyProperty::Action`), and anything else is a liveness property. `\A x \in S` distributes over these. An instance call `I!Op` or `I(x)!Op` whose body is temporal is expanded first (`Normalizer::inline_qualified`), from the instance definitions `config::apply_config` resolves with `checker::resolve_spec_instances`, the instance's own definitions written back as `I!Def` calls, so a `PROPERTY I!Spec` is checked as the refinement it states. `ENABLED` written in an instanced module binds the module's own variables: when the instance's definitions are substituted (`substitution::apply_instance_substitutions` for named and parameterized instances, `InstanceResolver::instantiate` for unnamed ones), a `substitution::InstanceAbstraction` gives each module variable a fresh name and each definition an abstract copy over the fresh names (key `<key>$abstract`, or `<key>~<copy>$abstract` for an unnamed instance, since what it copies can hold abstract copies of another one already: `substitution::InstanceNames`), and `ENABLED A` becomes `Expr::InstanceEnabled(bindings, A')`, which `eval` decides over the state variables plus the fresh ones, each holding its `WITH` expression's current value. An unnamed instance copies only the definitions and named instances that depend on the module's variables (`modules::varying_names`), so the abstract copies of one level are not copied at the next. A named instance `J` the module declares has an abstract twin (alias `<alias of J>$abstract`, made by `modules::declared_instances` and `InstanceResolver::instantiate`) whose `WITH` expressions see the module's variables by their fresh names and its definitions by their abstract copies, and `A'` reaches `J` through it, so `ENABLED J!Next` binds the module's variables too; this includes a `J` declared in a module the instanced module extends. `ENABLED` in the `WITH` expressions of `J` itself is rewritten in the same way while they are composed with those of the instance (`InstanceAbstraction::for_nested_instances`, `scoped_instance`). This holds for a `J` a `LET` in the module declares too, whose alias is one of the module's named instances. The abstraction records the names that operator parameters, quantifiers, `LAMBDA`s and `LET`s bind around the node being substituted (`with_bound`, from `substitute_bound` and `substitute_operator`), and does not rename them to abstract copies; inside the action, `substitute_expr` respects the binders itself. When `Normalizer::inline_qualified` puts an instance operator's body in the property, it rewrites the instance's definitions to qualified calls also where they are applied as infix operators (`ast::infix_key`), so `1 ++ 1` reaches the instance's `++` or its abstract copy. An infix definition is renamed to its abstract copy under its `ast::infix_key` too; an identifier the module declares as a constant or variable is not renamed, even when an infix definition has its name. Error messages show a fresh name as the variable it stands for (`InstanceAbstraction::written_variable`), and an abstract copy or twin by its written name (`ast::definition_display`, `ast::instance_display`). When a variable is mapped to an expression rather than a distinct variable, `WF_v(A)`/`SF_v(A)` in the module become their definitions over that `ENABLED`, so a refinement property is checked by the tableau engine. With the tableau engine (`Classification::Syntactic`) the level of `P` in `[]P` comes from `level::LevelAnalysis` (TLC's bound), and `[]A` with `A` an action is an error. A cfg `PROPERTY` turns liveness checking on.
- `CONSTRAINT`: states outside it are checked against invariants but not explored; for liveness they count toward WF/SF enabledness only.
- `VIEW`: states are deduplicated by the view's value (the first state reached is kept). `found_states::FoundStates` holds the states by index, without a `VIEW` each once, and under one an entry for each view value, so a state whose view reads the level can have several. When the view or a constraint reads what changes during the run (`eval::evaluation_is_observable`), `checker::GeneratedChecks` evaluates them for each initial state and successor as the walker generates it, with either engine (`eval::Observer::OfEach`), and equal successors with different answers are kept (`checker::successors_by_answer`). Under symmetry the view is minimized over the symmetry group when the group is small enough.

### Symmetry

`SymmetryConfig::canonicalize` maps each state to a representative of its orbit under the group of renamings that permute each symmetric set within itself, so two states are one exactly when a renaming maps one to the other, as in TLC (whose `SYMMETRY` keeps the least image of a state over the group generated by the given permutations). It does not try every renaming. It colors the elements by a refinement that every renaming preserves (individualization and refinement, as in graph canonical labeling): the state's values are flattened once into a tree whose subtrees without an element are replaced by their hash, and each round hashes every subtree through the current colors of the elements it holds (sets and functions as unordered collections) and refines an element's color by the hashes of the contexts it occurs in, each the chain of enclosing subtrees from its variable, until no color splits; elements the state does not hold keep a color of their own. When every element the state holds has its own color, the colors are placed in order on the set's elements in sorted order, which is one renaming, and its image is the representative. Otherwise the least shared color is split by giving each of its elements in turn a color of its own and refining again, depth first, and the representative is the least image over the renamings reached. Elements whose swap leaves the state unchanged lead to the same images, so only one of them is tried. A hash collision only leaves two colors joined, which costs more branches, never a wrong representative. The search keeps one path at a time, so memory grows with the search depth times the size of the state rather than with the number of renamings, and a function that cycles through `n` elements costs `n` branches, not `n!` renamings. Example with model values `p1, p2, p3` symmetric:

```
f = [p1 |-> 1, p2 |-> 0, p3 |-> 0], owner = p2  -> p1 holds 1, p2 is the owner, p3 neither
f = [p1 |-> 0, p2 |-> 0, p3 |-> 1], owner = p1  -> p3 holds 1, p1 is the owner, p2 neither
```

The refinement tells the three elements apart in both states, and the colors line up (`p1` with `p3`, `p2` with `p1`, `p3` with `p2`), so each state is renamed once, to the same representative. `f = [p1 |-> 0, p2 |-> 0, p3 |-> 0]` leaves all three with one color, but any two of them can be swapped without changing it, so one branch is tried at each split and the state is renamed once too.

Symmetric sets must consist of model values. `--check-refinement` cannot be combined with symmetry.

A cfg `SYMMETRY Name` is the value of `Name`, as TLC evaluates it (`checker::symmetry_of_definition`): each `Permutations(S)` it reaches through unions, zero-parameter definitions, `LET`s, operator calls and the taken branch of an `IF` on a constant contributes `S` without enumerating its functions; any other part is evaluated, and each domain on which it holds every permutation contributes that domain. As in TLC, the definition is not applied when the operator at its top, as written, has at least as many arguments as its value has permutations (a set of functions written out, `IF c THEN Permutations({a, b}) ELSE {}`, the same `Permutations` twice, `P2({a, b}, {c})`). The parser records that count for every zero-parameter definition before it inlines the definitions and calls it uses (`Spec::operator_arities`, kept through `EXTENDS` by `modules::merge_extended_declarations`): `Sym == Perms` applies `Perms` to no argument, whatever `Perms` holds. When the cfg replaces the definition (`Sym <- Other`), the count of `Other` is used (`config::replacing_definition`); a cfg value for it (`Sym = v`) is an error, as in TLC. A part that reads a variable or is not a set of functions on model values is an error, and so, as in TLC, is a definition TLC does not enumerate and one that is a `LET`. Whether TLC enumerates the value is judged from the definition's shape (`checker::tlc_set_form`) by a list of shapes TLC is known to enumerate (`Permutations`, a set written out, `{e : x \in S}`, a constant, filters, unions, intersections and differences of those, `UNION` of an enumerated set of them, `CHOOSE` among them, `DOMAIN` of a function built over one) and of shapes it does not (`[S -> T]`, `SUBSET`, and what those rules build from them), following definitions, operators and user infix operators with their arguments in place of their parameters, instance operators among the instance's own definitions only (a cycle through instance operators has no value and is not applied, before any evaluation), `LET`s, constant `IF`/`CASE` branches and elements of tuples, records and functions written out. A constant the cfg replaces (`P <- Def`) has the form of `Def`; one given a value is enumerated. A name bound by a set map takes the form of the members of its domain, and one bound by a function applied to an argument the form shared by that argument and the members of the domain (`Unknown` when they differ: TLC binds the argument when the function is written inline and a member of the domain when it is a definition, which the parser inlines); both are renamed apart, so a definition of the same name is never taken for it (`checker::TlcShapes`). Any other shape is not applied, with a warning naming it: not applying a symmetry only explores more states, where applying one TLC refuses could hide them. A permutation that completes no set (a single swap) is not applied, with a warning, where TLC applies the group it generates.

### Refinement

`refinement::RefinementSpec` resolves `Alias == INSTANCE M WITH ...` and, during the BFS, requires every initial state to satisfy `Alias!Init` and every transition to satisfy `Alias!Next` or leave the abstract state unchanged (`refinement::AbstractState`): all variables that `M` declares, the constants it declares that `Init` or `Next` uses, and, for a nested `M`, the variables around it that these use. A definition around a nested `M` is not part of the state itself: the variables that it reads are. A constant counts only in a step that changes what its expression in the instance reads. `modules::Instanced::uses` finds what is used when the instances are resolved, before the substitutions replace the names, through the definitions and the named instances of `M`. What `M` sees around it, `RefinementSpec::resolve` follows with `eval::state_reads` in the definitions and instances of the run.

## Liveness

Liveness runs after the BFS when `--check-liveness` is given or the cfg has a `PROPERTY`, and the spec has fairness or a liveness property.

### Graph construction

`check_liveness_properties` builds a `StateGraph` from the collected edges and adds a stuttering self-loop to every state that lacks one, since `[][Next]_v` always admits stuttering; fairness then rules out stutter cycles where a fair action stays enabled. An edge whose successor was renamed by symmetry or merged by `VIEW` records the state actually reached (`Edge::renamed`), and actions and step formulas are evaluated on it.

Under `SYMMETRY`, liveness is checked on the graph expanded by the symmetry group (`expand_by_symmetry`): every renaming of every representative, with steps renamed accordingly, built by BFS from the renamed initial states. The renaming of a step whose successor was stored as its representative is the inverse of the renaming `SymmetryConfig::canonical_form` maps that successor by, checked against the successor. When the expansion is over its budget of `--max-states` states (1,000,000 when none is given): the symmetry group's order times the representative states exceeds it, or the expanded graph grows past it; or when a `VIEW` is also set, or a recorded successor is not a renaming of its representative, the liveness properties are not checked (`unexpanded_symmetry`): the run ends with a liveness error naming the first property, since on representative states alone a property can be reported violated when it holds or hold when it is violated. A spec without liveness properties (fairness only) has nothing to check and passes. Verdicts are meant to match TLC without `SYMMETRY`, since TLC's symmetry reduction is unsound for liveness.

### Fairness

`liveness::FairnessTable::build` evaluates, once per graph, where each `WF_v(A)`/`SF_v(A)` step `<<A>>_v` is enabled and on which edges it is taken. Enabledness comes from explored edges, then successors outside the `CONSTRAINT`, then, if neither shows it, from `A`'s own successors (`angle_action_enabled_in`); the last check is skipped when `A` is provably a disjunct of `Next` (`is_sub_action`). Quantified fairness (`\A x \in S : WF_v(A(x))`) is expanded per element. `fair_components` performs an Emerson–Lei refinement: components that keep a WF action enabled without taking it are dropped, and for SF the `A`-enabled states are removed and the rest re-decomposed. `witness_cycle` builds a cycle through each fairness obligation, so every reported counterexample is fair.

### Tableau engine (default)

1. `ltl::Builder` translates `¬property ∧ temporal_assumptions` into NNF over atoms (state predicates, which may use `ENABLED`, and `[A]_v` step atoms). `~>`, `=>`, `<<A>>_v`, constant-domain quantifiers, and `WF`/`SF` used as obligations (`[]<>¬ENABLED <<A>>_v ∨ []<><<A>>_v`, `<>[]¬ENABLED <<A>>_v ∨ []<><<A>>_v`) are rewritten during the build. A bare state predicate as a property is read as `[]<>P`.
2. `ltl_check::compile` splits the top-level disjunction (up to 64 disjuncts) and builds a Manna–Pnueli tableau for each with `tableau::build` (at most 4096 nodes).
3. `ltl_check::find_behavior` searches the product of the state graph and the tableau for a reachable fair strongly connected set that fulfills every eventuality, reusing the `FairnessTable` through the product's projection onto states and edges. A hit becomes a lasso (prefix + cycle).

Formulas are built before the BFS, so an untranslatable property is reported as `PrepareSpecError::LivenessProperty` without exploring.

### Legacy engine

`--liveness-engine legacy` (the behavior before 0.16) checks only `[]<>P`, `<>P`, `<>[]P` and `P ~> Q` over state predicates (`liveness::find_violation`), with `[](P => <>Q)` read as `P ~> Q`. It classifies `PROPERTY` by rewriting (`Classification::Rewriting`).

### Verification against TLC

`tests/liveness_corpus/` holds specs, cfgs and a `manifest.json` of verdicts produced by TLC. `tests/liveness_oracle.rs` runs every case under both engines and re-validates each reported lasso with an independent evaluator (`tests/liveness_oracle/lasso.rs`); cases with a known divergence carry an xfail marker that must be removed once they agree. `scripts/liveness-oracle.sh` (needs `TLA2TOOLS` pointing to `tla2tools.jar`) re-derives the verdicts with TLC.

## Scenario Exploration (`scenario.rs`)

A scenario is a list of lines:

```
step: x' > x
step: "s1" \in active'
action: NTPSync
action: Cadence; tampered' = TRUE
```

`step:` picks a transition satisfying the expression (unprimed names refer to the current state, primed to the next). `action:` pins the transition to a named action, optionally with a further condition. `execute_scenario` replays the steps from each initial state in turn until one admits the whole scenario, reporting the available actions where a step finds no match. `execute_scenario_stuttering` additionally allows a bounded number of unobserved transitions between steps.

## Interactive Mode and Presenter

The TUI (`ratatui` + `crossterm`) has three entry points:

- `run_interactive` (`--interactive`): choose among enabled actions from any state, step back, and evaluate expressions in a REPL against the current state.
- `run_interactive_replay` (`--replay FILE`): step through a saved counterexample (`--save-counterexample`) with `n`/`p` or the arrow keys.
- `run_presentation` (`--present FILE`): step through a demo manifest's beats and variants.

## Demo Manifests

A manifest (`demo::Manifest`) names variants (spec, optional cfg, constants) and beats (title, note, a scenario or a replay file, a variant or a `compare` list, and `expect` / `expect_per_variant` assertions of the form `final:`, `all:`, `never:`, `step N:`). `demo::run_beat` loads each variant with `load::prepare_from_path`, replays the beat, and evaluates the assertions on the resulting trace. The same reports drive the CLI (`--present` with `--validate`, `--export-md`, `--export-html`, `--explorable`) and the MCP demo tools. The explorable HTML embeds the wasm engine and drives it through the `explore_*` bindings.

## MCP Server

`tla-mcp` (`src/bin/tla_mcp.rs`) serves the Model Context Protocol over stdio with `rmcp`. Tools:

| Tool | Runner function |
|------|-----------------|
| `validate_spec` | Parse and summarize (variables, constants with resolved values, invariants, warnings) |
| `list_invariants` | Invariants that `check_spec` will check |
| `check_spec` | Model check with required `max_states`, `max_depth`, `max_seconds` |
| `replay_scenario` | Scenario replay |
| `validate_demo`, `append_beat`, `export_demo_doc`, `export_demo_html` | Demo manifest tooling |

Each tool deserializes a `schema.rs` input type and calls the matching `mcp::runner` function; long-running tools run on `tokio::task::spawn_blocking`. `runner::prepare` mirrors the CLI pipeline (parse, `merge_extended_declarations`, auto-discovered or explicit cfg via `apply_config`, constants) with `quiet` output, and `check_spec` then calls `checker::check` and maps the `CheckResult` to a tagged `CheckOutcome` (`ok`, `invariant_violation`, `property_violation`, `deadlock`, `liveness_violation`, `limit_reached`, `error` with a `phase`, …). Outputs carry `schema_version` (`mcp::SCHEMA_VERSION`). The server exits on SIGTERM/SIGINT, and on Linux it requests SIGTERM when its parent process exits.

## WASM

`src/wasm.rs` (feature `wasm`) exposes:

- Checking: `check_spec`, `check_spec_with_config`, `check_spec_with_cfg`, `check_spec_with_options`, each returning a JSON `WasmCheckResult` (`success`, `error_type`, `error_message`, `states_explored`, `trace`, `dot`, `warnings`).
- Exploration: `explore_init` (initial states), `explore_next` (transitions from a state), `explore_eval` (an expression in a state) and `explore_invariants` (invariant results in a state). Each takes the spec source, cfg source and constants (and, except `explore_init`, a JSON state) and returns JSON. These back the explorable HTML export.

The WASM build has no filesystem: module loading from disk, DOT/trace file output and the modules listed under Crate Structure are excluded. See [WASM.md](WASM.md).

## Module System

- `INSTANCE M` / `I == INSTANCE M WITH p <- e`: `ModuleRegistry` loads `M.tla` from the spec's directory; `ModuleRegistry::merge_declarations` completes `M` with what it extends and instances (as `merge_extended_declarations` does for the root), and `resolve_instance_list` applies the substitutions to those definitions (`substitution::apply_substitutions`) and stores them in a thread-local map consulted by `QualifiedCall`. A named `INSTANCE` of an extended module is added to the root's `instances` by `merge_extended_declarations`; one declared in an instanced module is resolved too (`modules::declared_instances`), as `I!J` with `I`'s substitutions applied to `J`'s, and renamed so in `I`'s definitions. An instance's definitions refer to each other under keys of their own, `I.Op` (`scope_definitions`), and a qualified call evaluates `Op` with those keys added to the caller's definitions (`eval::with_instance_definitions`), so a `WITH` expression or an argument names the caller's definitions, as in TLC.
- Parameterized `I(x) == INSTANCE M WITH ...`: stored as a template (`ParameterizedInstance`); parameters and substitutions are applied at each `I(v)!Op` call. A named instance `J` declared in `M` becomes the template `I!J` taking `I`'s parameters before its own (`declared_instances`, `scoped_instance`, own parameters renamed apart where they would clash), and `I`'s template substitutes for each path to it, `J` by `I!J(x)` and `Q(a)` by `I!Q(x, a)` (`path_renames`, `instance_reference`); the parser writes `I(v)!J!Op` and `I(v)!Q(a)!Op` as calls of those templates, `I!J(v)!Op` and `I!Q(v, a)!Op`. The same holds for a parameterized `Q` in the module of a static `I`, as `I!Q(a)`.
- `EXTENDS` of user modules: merged into the spec after parsing (`merge_extended_declarations`) and loaded again by `prepare_spec` for evaluation. Redefining an extended operator is accepted (the extending module wins). A name that several of these modules define (`InstanceResolver::conflicts`) has one definition per module, kept under a key as a `LOCAL` one is, `D$LOCAL M`; each module's uses are renamed to the first that it imports (`Declarations::shown`), and the root's plain names are given last (`Declarations::show`). A specification without such a name is merged as it is.
- Standard modules named in `EXTENDS` or `INSTANCE` are handled by `stdlib.rs` and the evaluator rather than loaded from files.
- Nested modules: the lexer records where each module inside another opens and closes (`NestedModuleBound`), and `Parser::parse_nested_module` parses it as a `Spec` of its own, starting from the enclosing module's scope, into `Spec::nested_modules`. An `INSTANCE` or `EXTENDS` names it by its path, `M!N`; `ModuleRegistry::load` parses the file of the outermost module and takes the nested one from it, and `ModuleRegistry::link` gives the path, in the `EXTENDS` and `INSTANCE`s of a module, of an `N` it reaches through an `EXTENDS M`. The names a nested module sees around it are added to its `constants` and `vars` (`declare_enclosing_names` in the parser; `declare_enclosing_imports` in the registry for what the enclosing modules import), so an instance of it takes them from where it is declared by the implicit substitution, as any instance does for a name its `WITH` leaves out. `NestedScope::captured` lists them. A name that a nested module sees both around it and through its `EXTENDS` is the extended one: `ModuleRegistry::names_extended_in` finds these names after a first parse, and the text is parsed again with an `extended_key` for each, so that `Parser::forget_from_around` drops what is around it before the module is parsed and `name_own` leaves the standard operators as they are. In what the modules around define, such a name is replaced by an `around_key` (`Parser::keep_meanings_around`), one more name that the nested module sees around it; `ModuleRegistry::give_meanings_around` adds what it means to the `WITH` of each instance. With several modules around, `NestedScope::extends` lists what they extend from the innermost outwards, the order in which their names count. What a module sees of the modules it imports is computed in one place, `ModuleRegistry::imported_names` and `exported_names`: all that an extended module exports, only the definitions of one instanced without a name, and nothing `LOCAL` or captured, nor a name that a `LOCAL INSTANCE` brings in before another `INSTANCE` does (`shown_by_instances`). For the infix symbols that a standard module and one of the specification can both define, `shown_symbols` tells which of them comes first, and so whether the parser reads a use as the built-in operator. A file next to the specification named like a standard module counts for the symbols that it defines or imports, and what the modules around a nested module import comes after its `EXTENDS` and before its `INSTANCE`s. The names captured from around a nested module, the check for early uses and the paths through instances (`InstanceResolver::paths`) use it. The root and the modules it extends share one namespace, but for a name that several of them define, of which each module uses the first that it imports (`InstanceResolver::conflicts`); what a `LOCAL INSTANCE` brings in is kept under keys of its own, and `Scopes` remembers what replaces each such name, for the modules nested in the module that has it. The variables among the captured names that the module's definitions do not name do not count when `InstanceAbstraction::with_used_variables` decides whether the instance only renames variables and keeps its `WF`/`SF`. Without module loading (WASM), only an unnamed `INSTANCE` of a nested module without a `WITH` resolves (`Spec::nested_imports`).
- The definitions an unnamed `INSTANCE` brings in are kept under keys that number the copies of one merge and name its module (`Leaf!vs#0 of Mid`, `MergeOf`, `InstanceResolver::next_copy`). The modules are merged once for the cfg's properties and again for the run, so the keys have to be the same each time. An unnamed `INSTANCE` is in scope after it: `InstanceResolver::reject_early_uses` compares `Spec::definition_sites`, `assume_sites` and `InstanceDecl::site` with the site of the `INSTANCE` each imported name comes from.
- cfg substitutions and `LET` instances: `L!J!Op`, with `L` a `LET` instance, shows `Op` as written, while the definitions of `L`'s module see it replaced through `J`. When a cfg replaces operators, `J` is therefore resolved twice, under `L!J` and, for the uses, under `ast::used_alias` (`ModuleRegistry::nested_use`).
- A module written after the root module's `====` in the spec's file is the last place `ModuleRegistry::find_module` looks, after `<Name>.tla` next to the spec, the search paths and the standard modules, the order TLC resolves a name in. `lexer::trailing_modules` lists the top-level modules after the root as the parser reads each from a file of its own: the lexer runs each module to its closing `====` (comments, strings and nested modules as in any module; a line that does not lex is skipped, an unterminated comment ends the search), and between modules the next header is the first full header (`---- MODULE Name ----`, SANY's `BeginModule` and separator) outside a comment, with only blanks or comments before it on its line; the list is computed once per root file and kept in the registry (`ModuleRegistry::trailing_file`); a `MODULE` token opens a module only right after a `----` separator, so a proof's `BY DEF MODULE M` does not; the module is named by the spec's path followed by `<Name>.tla`, and `read_module_source` reads it as the spec's text with everything before its header blanked, so its spans and error lines are those of the spec's file. Modules written after the module of another file are not visible, as in TLC.

## Output and Export

- Human output: `format_trace_with_actions` prints each state with the action that produced it; `--verbose` adds detail.
- JSON: `check_result_to_json`, and `error_to_json` for a failure before the check (`--json`).
- `CheckResult::reported_trace` is the trace a run reports, also under `--json` and `--continue`; `--trace-json` writes it, with the prefix and the cycle apart for a liveness violation; `--save-counterexample` writes it with spec path, invariant and actions for `--replay`; `trace_io` converts values for both.
- `--export-dot` writes the state graph through `export::export_dot` in the selected `--dot-mode`.

## Testing

```
tests/
├── oracle.rs                       # specs under test_cases/ (pass, violate, error, walker probes, official examples)
├── liveness_oracle.rs              # TLC-confirmed liveness corpus, both engines
├── liveness_oracle/lasso.rs        # independent lasso validator used by liveness_oracle.rs
├── liveness_corpus/                # specs/, cfgs/, manifest.json
├── liveness_regressions.rs         # liveness regression cases
├── cfg_temporal_property_dispatch.rs  # PROPERTY classification under both engines
├── mcp_integration.rs              # MCP runner functions called in-process
├── cli_version.rs                  # --version/--help of the built tla and tla-mcp binaries
├── action_labels.rs, enabled_in_next.rs, primed_calls.rs, primed_operators.rs,
│   scenario_initial_states.rs, scenario_stuttering.rs
└── explorer/                       # Playwright test of the exported explorable HTML (see its README)

test_cases/
├── should_pass/  should_violate/  should_error/  official/
├── walker/  primed_calls/  demo/
└── benchmark/                      # specs used by benches/model_checking.rs
```

```bash
cargo test                          # unit and integration tests
cargo test --test oracle            # spec oracle
TLA_ENGINE=inference cargo test --test oracle   # the oracle under the legacy successor engine
cargo bench                         # Criterion benchmarks (benches/model_checking.rs)
```

`scripts/regression-sweep.sh [BASELINE_REF] [SAMPLES_DIR] [MAX_STATES]` builds a baseline ref and the working tree and compares their normalized output over a directory of sample specs; any difference in a result line is a behavior change to explain. `scripts/liveness-oracle.sh` is described under Liveness.

## Performance Notes

- `IndexSet<State>` gives O(1) deduplication with stable indices for parent pointers and edges.
- `State` is a `Vec<Value>` indexed by variable position, and `Value` collections are `Arc`-shared, so cloning a state copies pointers rather than collections.
- `Env` is a linear association list with an `Arc` pointer-equality fast path for the latest names; the others are found by a scan of one number for each name, and the texts are compared where it is the same.
- Edges are collected only when liveness checking or DOT export needs them.
- Symmetry reduction and `VIEW` reduce the explored state space; the liveness check under symmetry works on the expanded graph and is bounded by `--max-states`, or by 1,000,000 states when none is given; over that budget it gives no verdict.
- Successor generation, deduplication and parent bookkeeping are sequential; the checker is single-threaded.
- `--features profiling` reports time spent in `init_states` and `next_states`; `--features dhat` profiles heap allocation.
