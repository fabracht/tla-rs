# tla-rs

A TLA+ model checker and interactive exploration tool written in Rust.

tla-rs verifies TLA+ specifications by exploring all reachable states, checking invariants, and reporting counterexamples. Beyond pass/fail checking it offers an interactive TUI for stepping through state spaces, scenario-driven exploration, property-satisfaction analytics, parameter sweeps, tested demo walkthroughs (with an optional in-browser explorer), and an MCP server for agentic clients. The core library compiles to WebAssembly for browser embedding. It's a lightweight alternative to the official TLC model checker for specs that fit its supported subset.

## Installation

From crates.io (installs both `tla` and the `tla-mcp` server):

```bash
cargo install tla-checker
```

From a working copy:

```bash
cargo build --release
```

The binaries will be at `target/release/tla` and `target/release/tla-mcp`. Prebuilt binaries are also available via Homebrew (`brew install fabracht/tla/tla-mcp`), an install script, or GitHub releases — see the [MCP Server guide](MCP.md#install).

## Quick Start

```bash
tla spec.tla
tla spec.tla -c 'N=5' -c 'Procs={"p1","p2","p3"}'
tla spec.tla -c 'Proc={a,b,c}' --symmetry Proc
tla spec.tla --config model.cfg
tla spec.tla --quick    # limit to 10,000 states
tla spec.tla -i         # interactive TUI
```

Constants accept integers (`42`), booleans (`TRUE`), quoted strings (`"hello"`), sets (`{1,2,3}`), tuples (`<<1,2>>`), records (`[hp |-> 100]`), and functions (`a :> 1 @@ b :> 2`).

A bare identifier is a **model value** — an uninterpreted, pairwise-distinct atom, matching TLC. `n1` is not equal to the string `"n1"`, so `-c 'Proc={a,b,c}'` yields three model values, not three strings. A name such as `p_1`, one character followed by an underscore and more, makes a **typed** model value, as in TLC: comparing it with anything but a model value of its type or one without a type is an error, which finds mistakes such as `pc = p_1` where `pc` is a string. Symmetry reduction requires a set of model values (`--symmetry` rejects a set of quoted strings, as TLC does).

## Options

The most common options are below. The [CLI Guide](CLI_GUIDE.md#options) lists every option, and `tla --help` prints them.

| Option | Description |
|--------|-------------|
| `-c`, `--constant NAME=VALUE` | Set a constant value |
| `-s`, `--symmetry CONST` | Enable symmetry reduction for a set constant |
| `--config PATH` | Load TLC-style cfg file (auto-discovers `Spec.cfg` next to `Spec.tla`) |
| `--max-states N` | Maximum states to explore (default: no limit) |
| `--max-depth N` | Maximum trace depth (default: no limit) |
| `-q`, `--quick` | Quick exploration (limit: 10,000 states) |
| `--export-dot FILE` | Export state graph to DOT format |
| `--dot-mode MODE` | DOT mode: `full`, `trace`, `clean` (default), `choices` |
| `--allow-deadlock` | Allow states with no successors |
| `--check-liveness` | Check liveness and fairness properties |
| `--liveness-engine E` | `tableau` (default: checks any temporal property as TLC does) or `legacy` (see the [CLI Guide](CLI_GUIDE.md#liveness)) |
| `--continue` | Continue past invariant violations |
| `--count-satisfying NAME` | Count states satisfying a definition (repeatable) |
| `--sweep NAME=V1;V2;...` | Sweep a constant across values, compare results |
| `--scenario TEXT` | Explore a specific scenario (or `@file`) |
| `-i`, `--interactive` | Interactive TUI exploration mode |
| `--present FILE` | Run a demo manifest (`.json`/`.toml`); TUI walkthrough, or `--validate` for a pass/fail report |
| `--export-md FILE` | With `--present`: write a Markdown walkthrough |
| `--export-html FILE` | With `--present`: write a self-contained HTML walkthrough |
| `--explorable` | With `--export-html`: embed the wasm engine for in-browser state exploration |
| `--validate` | Parse and validate the spec, and every module it reaches through `EXTENDS` or `INSTANCE`, without model checking |
| `--json` | JSON output |
| `-v`, `--verbose` | Verbose output (depth breakdowns, etc.) |
| `-V`, `--version` | Show version information |

## Exit status

`tla` exits with TLC's statuses (`tlc2.output.EC.ExitStatus`), so a script or tool that reads TLC's verdict from its exit status reads tla-rs's the same way:

| Status | Outcome |
|--------|---------|
| 0 | No error found |
| 1 | Invalid command line; `--max-states` or `--max-depth` reached with no violation found; a failed `--scenario`, `--sweep`, `--replay` or `--present` run |
| 10 | An `ASSUME` is FALSE or fails to evaluate, or a cfg `POSTCONDITION` that is FALSE or fails when nothing else does |
| 11 | Deadlock |
| 12 | Invariant violated (also a `PROPERTY` of the form `[]P`) |
| 13 | Temporal property violated: a liveness property, a `PROPERTY` action part `[][A]_v` or initial-state predicate, or the `--check-refinement` mapping |
| 14 | `Assert` failed on a transition during the state search: in `Next`, a `CONSTRAINT`, `ACTION_CONSTRAINT`, `VIEW` or `PROPERTY` action part, or an invariant of a successor outside the `CONSTRAINT` |
| 75 | Evaluation error in `Init`, `Next` (also no next-state relation), an invariant on an initial state or on a successor outside the `CONSTRAINT`, a `CONSTRAINT`, `ACTION_CONSTRAINT`, `VIEW`, action property or instance |
| 76 | Evaluation error (also a failed `Assert`) in an invariant on an explored state past the initial states |
| 150 | The spec or a module it uses does not parse, or a definition it uses did not parse |
| 151 | cfg error: the cfg cannot be read or parsed, names something the spec does not define (other than a `POSTCONDITION`), leaves a constant without a value, has a `PROPERTY` tla-rs cannot check or a `CONSTRAINT` or `ACTION_CONSTRAINT` that is a constant equal to FALSE, or a `VIEW` that is a constant, or there is no initial predicate (no `Init` definition and no cfg `INIT`, a `SPECIFICATION` whose initial-state conjunct is `FALSE`, or, in a spec with variables, missing or `TRUE`) |
| 255 | Other errors: any evaluation error while checking liveness, including a failed `Assert` (TLC exits 14 for some of those), an invalid `SYMMETRY`, no initial states where the check cannot tell that `Init` has none (see [SYNTAX_STATUS.md](SYNTAX_STATUS.md)), a `POSTCONDITION` that is undefined, takes parameters or is a constant TRUE or FALSE |

Under `--continue`, every invariant is checked on an initial state, and on any other state those up to the first violated one, as in TLC. A run that found violations exits 12 when one of them is an invariant violation and 13 otherwise (TLC `-continue` exits 0, or 10 when a `POSTCONDITION` fails). When an evaluation error ends such a run, the violations found before it are listed and the exit status is the error's, as in TLC. The counts of `--count-satisfying` are reported however the search ends. `--quick` exits 0 when it stops at its state limit without a violation.

## Documentation

| Guide | Contents |
|-------|----------|
| [CLI Guide](CLI_GUIDE.md) | Full options reference, configuration files, scenarios, demo walkthroughs (incl. the `--explorable` browser explorer), interactive mode, analytics, output, and state-graph visualization |
| [TLA+ Support](TLA_SUPPORT.md) | Supported operator subset, module instances, spec structure, and limitations |
| [WebAssembly](WASM.md) | Browser-embeddable WASM API, including the live stepping bindings |
| [MCP Server](MCP.md) | `tla-mcp` install, client registration, and tool reference |
| [Syntax Status](SYNTAX_STATUS.md) | Operator-by-operator coverage table |
| [Architecture](ARCHITECTURE.md) | Internal design |
| [Practical TLA+ Guide](USER_GUIDE_TO_PRACTICAL_TLA.md) | Worked guidance for writing checkable specs |

## License

Licensed under either of [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.
