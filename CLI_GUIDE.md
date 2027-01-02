# CLI Guide

Detailed usage for the `tla` command-line tool. See the [README](README.md) for installation and a quick start.

```
tla <spec.tla> [options]
```

## Options

This is the full list printed by `tla --help`.

### Constants and limits

| Option | Description |
|--------|-------------|
| `--constant`, `-c NAME=VALUE` | Set a constant value (formats under [Configuration Files](#configuration-files)) |
| `--symmetry`, `-s NAME` | Enable symmetry reduction for a set constant of model values |
| `--config PATH` | Load a TLC-style cfg file (default: `Spec.cfg` next to `Spec.tla`, if present) |
| `--max-states N` | Maximum states to explore (default: no limit) |
| `--max-depth N` | Maximum trace depth (default: no limit) |
| `--max-powerset N` | Max set size for `SUBSET` enumeration (default: 20) |
| `--max-permutations N` | Max set size for `Permutations` (default: 10) |
| `--max-subbag N` | Max total copies for `SubBag` enumeration (default: 20) |
| `--quick`, `-q` | Quick exploration (limit: 10,000 states) |

### Checking

| Option | Description |
|--------|-------------|
| `--allow-deadlock` | Allow states with no successors |
| `--allow-unassigned-stutter` | Treat a variable an action leaves unassigned as `UNCHANGED` instead of reporting an error |
| `--symbolic-integers` | No effect, accepted for older scripts: `Nat` and `Int` are always infinite sets. Membership (`1000 \in Nat`) is exact, and enumerating them (`\A n \in Nat : P`, `x \in Nat` in `Init`) is an error, as in TLC; replace the set to check a finite part, such as cfg `CONSTANT Nat <- Small` with `Small == 0..3` |
| `--check-liveness` | Check liveness and fairness properties (see [Liveness](#liveness)) |
| `--liveness-engine E` | `tableau` (default) or `legacy` |
| `--check-refinement ALIAS` | Verify `Spec => ALIAS!Spec` for a non-parameterized `INSTANCE` alias |
| `--continue` | Continue past invariant violations (see [Analytics](#analytics)) |
| `--count-satisfying NAME` | Count states satisfying a definition (repeatable) |
| `--sweep NAME=V1;V2;...` | Sweep a constant across values and compare results |
| `--validate` | Parse and validate the spec without model checking |
| `--list-invariants` | Show the detected invariants and exit |

### Exploration

| Option | Description |
|--------|-------------|
| `--scenario TEXT` | Explore a specific scenario (or `@file`; see [Scenarios](#scenarios)) |
| `--interactive`, `-i` | Interactive TUI exploration mode |
| `--replay FILE` | Replay a saved counterexample in the TUI (see [Counterexample Files](#counterexample-files)) |
| `--present FILE` | Run a demo manifest, `.json` or `.toml` (TUI, or `--validate` for a report) |
| `--export-md FILE` | With `--present`: write a Markdown walkthrough |
| `--export-html FILE` | With `--present`: write a self-contained HTML walkthrough |
| `--explorable` | With `--export-html`: embed the wasm engine for in-browser state exploration |

### Output

| Option | Description |
|--------|-------------|
| `--verbose`, `-v` | Verbose output (depth breakdowns, etc.) |
| `-vv` | Debug output |
| `--json` | Output results in JSON format |
| `--export-dot FILE` | Export the state graph to DOT format |
| `--dot-mode MODE` | DOT mode: `full`, `trace`, `clean` (default), `choices` |
| `--trace-json FILE` | Export the counterexample trace to JSON |
| `--save-counterexample FILE` | Export the counterexample with metadata for `--replay` |
| `--version`, `-V` | Show version information |
| `--help`, `-h` | Show help |

## Configuration Files

tla-rs supports TLC-compatible `.cfg` files. If `Spec.cfg` exists next to `Spec.tla`, it is loaded automatically. Use `--config PATH` to specify an explicit path.

```
CONSTANT RM = {rm1, rm2, rm3}
INIT TPInit
NEXT TPNext
INVARIANT TPTypeOK
CHECK_DEADLOCK TRUE
```

Supported directives:

- `INIT`/`NEXT`, or `SPECIFICATION` (temporal formula in `Init /\ [][Next]_vars` form, with exactly one `[][Next]_v` conjunct, as in TLC)
- `CONSTANT`/`CONSTANTS`: `Name = value` assignments, or `Name <- Def` substitutions. A constant `Name` takes the value of `Def`, which is a zero-parameter definition, another constant with a value, or `Nat`, `Int`, `BOOLEAN` or `STRING`. When `Def` reads the search (`TLCGet` or a `TLCSet` register), directly or through other definitions, `Name` stands for `Def` and is evaluated at each use, as in TLC. `Def` must have a value before the search as well, where the level is 1 and no register is set, so `Def == TLCGet(1)` is an error, and `Def == Len(Trace)` too, since `Trace` has no value there. `Def` can use `Name` itself, directly or through other definitions, constants or instances. It is an error only where the evaluation of `Name` does not end (TLC stops there with a StackOverflowError), so `Def == IF TLCGet("level") < 9 THEN 1 ELSE Name` is fine in a search of 8 levels. A function whose body uses `Name` (`Def == [n \in 0..3 |-> IF n = 0 THEN 1 ELSE Name[n - 1]]`) is an error too, although TLC, which evaluates the body when the function is applied, accepts it. A constant operator (`CONSTANT F(_)`) becomes the operator `Def`, which must take as many arguments, wherever it is called: in the spec, the modules it extends and the modules it instances through an explicit or implicit `WITH`. Any other `Name` is an operator: one the spec defines, directly or through the modules it extends or instances, or a built-in (`Nat`, `Int`, or an operator of the standard modules such as `Seq` or `Cardinality`). As in TLC, the definition of it that the spec sees is replaced by `Def` wherever that definition is used. The spec shares a definition with the module that writes it when it extends that module, or names it in an `INSTANCE` without an alias and the module has no constants or variables. An `INSTANCE` of a module with constants or variables of its own, and every `LOCAL INSTANCE`, makes a copy: the one the spec holds is replaced, while the instanced module, and another module with a copy, keep the written one. The same holds for a built-in operator of a standard module: it is replaced where the spec's own definition of it is used, and a module that has a `LOCAL INSTANCE FiniteSets` keeps its `Cardinality`. A module that defines its own operator of that name keeps it too. `I!Name` through an instance (named, parameterized, nested or `LET`) still names the written definition, as TLC replaces the name the spec looks up and not the definitions an instance copies, while `I!UsesName` sees the replacement. `Def` must take the same number of arguments, and may be `Nat`, `Int`, `BOOLEAN` or `STRING` (`Init <- MCInit`, `Seq <- LimitedSeq`, `Nat <- Int`). `Name = value` gives an operator that value whatever its arguments (`Cardinality = 9`), a built-in one too. A built-in operator the spec does not see, because it neither extends nor instances the standard module, cannot be replaced: `<-` is an error and `=` is ignored, as in TLC, and so is a value for `BOOLEAN` or `STRING`. A value given with `--constant` follows the same rules. When the cfg replaces a `Name` twice, the last line holds. A name on the right of one unscoped `<-` cannot be on the left of another (`A <- B` with `B <- C`), as in TLC. A substitution scoped to a module, `Name <- [M] Def` or `Name = [M] value`, replaces the definition of `Name` that module `M` sees instead of the one the spec sees, as TLC does: `Ballot <- [Voting] MCBallot` replaces `Ballot` in a `Voting` the spec instances, wherever that definition is used (in `M`, in the modules extending it, through every `INSTANCE` of it), while a definition of the same name in another module, the root included, keeps its own. `M` may extend or instance the module that writes the definition, or be a standard module (`Cardinality <- [FiniteSets] MyCard`), and a built-in operator scoped to a module (`Nat <- [ZSequences] ZSeqNat`) is replaced everywhere by `<-`, while `=` leaves a built-in alone, as in TLC; when `M` instances that module with substitutions, only `M`'s copy of the definition is replaced, including where the spec reaches it through `I!Name`. A scoped substitution replaces the definition only where it is used: a cfg directive naming the definition itself (`INVARIANT Name`, `INIT Name`, `SPECIFICATION Name`) still checks it as written, even when `M` is the spec's own module, whereas a definition using it (`INVARIANT UsesName`) sees the replacement, as in TLC. Likewise `L!Name` through a `LET L == INSTANCE ...` keeps the written definition when `Name` takes no arguments, while the uses of `Name` inside that module (`L!UsesName`) see the replacement, as in TLC, which makes a `LET` instance only when it evaluates it and records a scoped replacement on the definition's body: `L!Name` sees it for an operator with arguments, and when the body of `Name` is a number or string literal, which takes the value given to that literal in the module writing it, so a copy `M` holds through `INSTANCE ... WITH` keeps the written value unless the module it copies gives one. tla-rs also replaces such a literal for `Name <- [M] Def`, where TLC throws a ClassCastException. When the cfg replaces both `M`'s copy and the definition it copies, `M` and its instances see the replacement of the copy. When several scoped directives replace the same definition (`M` and a module extending it share it), a `<-` wins over a `=`, then the one scoped to the module TLC processes last (a module after those it extends or instances), then the last one in the cfg. A module that reaches both a replaced copy and a replaced definition it copies sees the copy's replacement. A scoped directive beside an unscoped one for the same definition (`Num = 9` and `Num = [M] 5`) leaves the uses to the unscoped one and shows through `I!Num` of an instance of `M`, as in TLC. An unscoped `Name <- Def` never reaches `L!Name`; a copy held through nested `INSTANCE`s (`I!Name` where `I`'s module instances `M` with substitutions) is replaced. `Def` is a definition the spec sees, or a constant the cfg substitutes (`N <- MyN` with `Op <- [M] N`). An `M` that is not a module of the spec, or a `Name` that `M` does not define or declares a constant, is an error for `<-` (TLC's "the identifier Name does not appear in the specification"); for `=` the directive is ignored, as in TLC
- `INVARIANT`/`INVARIANTS` and `PROPERTY`/`PROPERTIES`. Without an `INVARIANT` section, the definitions named `Inv*`, `TypeOK*` or `NotSolved*` are checked as invariants, except those that another directive names
- `SYMMETRY`: a definition that is `Permutations(S)`, for `S` a constant or defined set of model values, or a union of them (through other definitions too); as in TLC, a part of the union that is not a `Permutations` (an explicit permutation, say) is ignored with a warning, and two sets with an element in common are one symmetric set. A definition TLC rejects is an error: a part that reads a state variable (`{x}`, `Permutations({x})`), a set written out with a literal that is not a permutation (`{1}`, a tuple), or an empty set
- `CHECK_DEADLOCK TRUE|FALSE` (`FALSE` is the same as `--allow-deadlock`)
- `SYMBOLIC_INTEGERS TRUE|FALSE`: no effect, as `--symbolic-integers`; `FALSE` gives a warning
- `CONSTRAINT`/`CONSTRAINTS`: states outside the constraint are still checked against invariants, as in TLC, but not explored further
- `ACTION_CONSTRAINT`/`ACTION_CONSTRAINTS`: a transition that falsifies the constraint (an action, so it may use primed variables) is not taken; its successor is still checked against invariants, as in TLC, but not explored from that transition. A constraint of either kind that is a constant equal to FALSE is an error, as in TLC (one with a quantifier, a call or anything else that could take long only when the search evaluates it)
- `VIEW`: states with the same view value are treated as one state, and a state is explored once for each view value it has when the `VIEW` reads something that changes during the search, such as `TLCGet("level")` or a register set by `TLCSet`. A `VIEW` that is a constant would end the search after one state, so it is an error, as in TLC. One that is only a number or a string gets a warning instead. Liveness properties are still checked on all states, explored a second time without the `VIEW`, up to `--max-depth`, `--max-states` (by default 10,000 states or 4 times the states kept, whichever is larger) and about 150 MB of values or 4 times what the first search holds; past a limit, as with a variable that records the whole history, they are checked on the states kept, with a warning, since a violation can then be missed or reported where there is none. The second search takes as long as one of that many states without the `VIEW`, so give a lower `--max-states` when `Next` is slow to evaluate. Give a `VIEW` finitely many values: under one with unboundedly many, such as `<<x, TLCGet("level")>>` without a `CONSTRAINT` on the level, the search never ends, and a violated liveness property is not reported, because it is checked once the search is complete, while TLC also checks it during the search.
- `POSTCONDITION`/`POSTCONDITIONS`: conditions on the whole search, such as `TLCGet("distinct") = 4`, evaluated in order once it ends, also after a violation, but not after a limit; the first that is FALSE or fails gives exit status 10 when nothing else failed

`ALIAS` and `_RL_REWARD` are parsed but ignored with a warning, such as `ALIAS 'A' is not yet supported, ignoring`. `_POSSIBLE` and `_PERIODIC`, which can change the verdict, are errors.

CLI flags override cfg values.

`CONSTANT` values (and `-c` on the CLI) accept integers (`42`), booleans (`TRUE`/`FALSE`), strings (`"hello"`), bare identifiers as model values (`rm1`), sets (`{a, b}`), tuples (`<<1, 2>>`), records (`[hp |-> 100, mp |-> 50]`), and functions built with `:>`/`@@` (`d1 :> 1 @@ d2 :> 2`, left-biased on key collisions). All shapes nest. The set-of-functions form `[S -> T]` is a spec-level expression, not a concrete value, so it is not accepted here.

## Scenarios

Drive the checker along specific execution paths using TLA+ expressions:

```bash
tla spec.tla --scenario "step: count' = count + 1
step: count' = count + 1
step: count' = count + 1"
```

Or load from a file with `--scenario @scenario.txt`. Each line picks the next transition and is one of:

- `step: <expr>`: a TLA+ predicate over current (unprimed) and next (primed) state variables. Constants from the cfg or `-c` resolve inside it.
- `action: <Name>`: the transition produced by the named action.
- `action: <Name>; <expr>`: the named action, further constrained by a predicate.

```
step: x' > x                    # x increases
step: "s1" \in active'          # s1 becomes active
step: pc'["p1"] = "critical"    # p1 enters critical section
action: NTPSync
action: Cadence; tampered' = TRUE
```

`action:` lines remove the need for a synthetic action-tag variable in the spec. The [time-integrity example](examples/time-integrity/WALKTHROUGH.md) uses them throughout.

## Demo Walkthroughs

`--present` runs a *demo manifest* — a `.json` or `.toml` file beside the spec that bundles named variants (spec + cfg / constant overrides) and ordered "beats". Each beat runs a scenario or replay against one or more variants and checks assertions, producing a guided, tested walkthrough of how a spec behaves.

```bash
tla --present demo.json                        # guided TUI walkthrough
tla --present demo.json --validate             # non-interactive pass/fail report
tla --present demo.json --export-md out.md      # tested Markdown walkthrough
tla --present demo.json --export-html out.html  # self-contained offline HTML
```

`--export-html` writes a self-contained, offline HTML walkthrough (variant compare, step navigation, change highlighting, inline assertion results).

Adding `--explorable` additionally embeds the wasm engine in the file, turning the walkthrough into a live state explorer — step through enabled actions from any state (number-key hotkeys, actions grouped by name) and see invariant results per state, like a lighter [Interactive Mode](#interactive-mode) in the browser. A parametric action (one whose `Next` disjunct picks from a domain, e.g. `\E v \in 0..MaxTime : wallClock' = v`) is not rendered as one button per value — its variants are factored into the shared effect (shown once) plus one value picker per variable that differs, with cascading selection when several vary. So a reboot that chooses both an offline duration and a boot-time wall clock becomes two dropdowns, not their cross-product. The explorable export must be built with the `embed-wasm` feature (run `cargo make wasm` first to produce the inlined `pkg/` artifacts):

```bash
cargo make wasm
cargo build --release --features embed-wasm
tla --present demo.json --export-html explorer.html --explorable
```

The engine is base64-inlined and instantiated synchronously, so the file stays fully self-contained and works over `file://`. File-based `INSTANCE` modules aren't available in the browser, so the explorable export works with single-file specs. Prebuilt release binaries are built with `embed-wasm`, so an installed `tla` supports `--explorable` directly.

## Interactive Mode

Launch the TUI with `-i` to step through state spaces manually. You can select and take transitions, backtrack, evaluate expressions in a REPL, trace variable changes across history, test hypotheses against all visited states, and toggle guard condition display. Actions with many variable changes expand inline so you can see exactly what each transition does.

![Interactive mode — navigating the C-3PO asteroid field spec](falcon-escape.gif)

Key bindings: `↑`/`↓` (or `k`/`j`) select actions, `Enter` takes the selected action, `→`/`Space` expands grouped changes, `←` collapses, `b` backtracks, `e` opens the REPL, `t` shows variable trace, `h` tests a hypothesis, `g` toggles guards, `w` random walks N steps, `u` steps until a condition holds, `s`/`l` save/load traces, `r` resets to initial state, `q` quits.

```bash
tla examples/c3po_asteroid_field.tla -c 'Density=3' --allow-deadlock -i
```

## Liveness

A cfg `PROPERTY` (or `--check-liveness`) turns on temporal checking. Fairness comes from the `WF_vars`/`SF_vars` conjuncts of the cfg `SPECIFICATION`, including quantified ones (`\A p \in P : WF_vars(Enter(p))`), ones behind an operator with parameters, a recursive operator (up to 256 nested calls), a `LET` or an instance (`Fair(vars)`, `I!Fair`), and ones a constant `IF` selects. Any other temporal conjunct, such as `WF_vars(A) \/ WF_vars(B)`, is an assumption about the behaviors as a whole: it holds when one disjunct does. Without a cfg that defines the behavior, `--check-liveness` takes the fairness from `Spec`, or else from the only definition with a temporal formula and a name that ends in `Spec`; one listed under `PROPERTY` is checked and never assumed, and one that is only an operator of an instance (`RefinedSpec == A!Spec`) is not taken unless it is called `Spec`. A warning names the definitions it leaves out, and none is applied when there are several that differ and no `Spec`. Name the one to use with `SPECIFICATION`.

```
SPECIFICATION Spec
PROPERTY Progress
```

Each `PROPERTY` is split into the parts TLC checks separately:

| Conjunct | Checked as | Failure |
|----------|------------|---------|
| state predicate `P` | on every initial state | property violation (kind `init`) |
| `[]P` | an invariant, named after the property | invariant violation |
| `[][A]_v` | on every transition that changes `v` | property violation (kind `action`) |
| anything else | liveness, after the state search | liveness violation with a prefix and a cycle |

A predicate `P` or a step formula `[][A]_v` that reads something that changes during a step of the search, such as a register set by `TLCSet` or `TLCGet("generated")`, is checked right after each state is generated, as in TLC. A `[][A]_v` is then checked on each copy when a state has the same successor several times. With `--continue`, each copy that violates it is counted.

Two liveness engines are available through `--liveness-engine`:

- `tableau` (the default) checks any temporal formula over state predicates and `[][A]_v` / `<<A>>_v` steps, as TLC does: disjunctions, nested temporal operators, negation, `IF` and implication over temporal formulas, `\A`/`\E` over constant sets, `ENABLED` in state predicates, and `WF`/`SF`. It classifies `PROPERTY` conjuncts on their syntax as TLC does and enforces the temporal conjuncts of the `SPECIFICATION` other than `WF`/`SF` as assumptions. A property that uses `TLCGet`, `RandomElement` or the time built-ins is rejected before the state search. The tableau of a property and the assumptions together has at most 4096 nodes; past that the check stops with "the temporal formula needs more than 4096 tableau nodes". Plain fairness, `\A p \in 1..N : WF_vars(A(p))` included, adds none, but `\A p \in 1..N : WF_vars(A(p)) \/ WF_vars(B(p))` multiplies them with each `p` and reaches the limit at `N = 4`.
- `legacy`, the engine before 0.16, checks only `[]<>P`, `<>P`, `<>[]P` and `P ~> Q` over state predicates, with `\A x \in S` distributed over them, and rejects other properties. It does not apply the temporal conjuncts of the `SPECIFICATION` other than `WF`/`SF` and warns about them: a violation it reports may be one they exclude. One that cannot be translated is an error when a liveness property is checked, as under the tableau engine.

With `tableau`, `WF`/`SF` in a `PROPERTY` is something to prove, not an assumption, so a property can be a whole abstract specification. With `ASpec == AInit /\ [][ANext]_v /\ WF_v(A)`, `PROPERTY ASpec` checks `AInit` on the initial states, `[][ANext]_v` on every step, and the fairness as liveness. `ENABLED A` holds in a state when `A` has a successor from it, whether or not `Next` takes it.

```bash
tla spec.tla --liveness-engine legacy
```

Infinite stuttering is always considered, as in TLC, so an action that may stall forever needs no explicit `UNCHANGED vars` disjunct; fairness rules out the stalls it forbids.

## Analytics

These flags are for understanding *how* a protocol fails, not just *whether* it fails.

Without `--continue`, the checker stops at the first violation. With it, violations are collected and counted per-invariant across the full state space: all of an initial state, and the first violated invariant of any other state, as in TLC. When an evaluation error ends the search, the violations found before it are listed, then the error, and the exit status is the error's, as in TLC:

```bash
tla spec.tla --allow-deadlock --continue
```

`--count-satisfying` measures what fraction of reachable states satisfy a predicate, or of the states checked when the search ends early. Add `--verbose` to get per-depth breakdowns showing at which exploration depth violations start appearing. States in which the definition has no boolean value, because its evaluation fails, count as not satisfying it, and a line below the result says how many there are and why:

```bash
tla spec.tla --allow-deadlock --continue \
  --count-satisfying InvSafety --verbose
```

`--sweep` varies a constant, `Nat` or `Int` across multiple values and produces a comparison table, useful for sensitivity analysis. What a run found wrong, a violation or an error, is printed below the row of its value, with `--continue` each violated invariant and property and how often, and the exit status is then 1:

```bash
tla spec.tla --sweep 'N=2;3;4;5' --count-satisfying Inv --allow-deadlock
```

`--json` returns structured data including `properties` array with `depth_breakdown` per property. Of a sweep it is one object, with what a single run prints for each value as its `result`: `{"constant": "N", "runs": [{"value": 2, "result": {"status": "ok", ...}}, ...]}`. A failure before the check starts, such as an unknown option, a spec that does not parse or a cfg that cannot be applied, is `{"status": "error", "error": "<message>"}`, and standard error shows it too, with the hints that belong to it. `--validate`, `--list-invariants`, `--scenario`, and `--present` with `--validate` or an export, print text also with `--json`; the object comes after it when they end in such a failure.

### The C-3PO Example

C-3PO famously calculates "the possibility of successfully navigating an asteroid field is approximately 3,720 to 1." The spec `examples/c3po_asteroid_field.tla` models the Empire Strikes Back asteroid chase: variable-damage asteroid impacts, TIE fighter attacks, TIEs getting destroyed by asteroids, hiding in the space slug's cave, mynock damage, escaping the exogorth's mouth, and the only real escape — attaching to a Star Destroyer's hull and floating away with the garbage. No hyperspace: the hyperdrive is dead.

The `Density` constant controls asteroid damage range (1..Density). Higher values create more damage variants per action, biasing the state space toward destruction.

```bash
tla examples/c3po_asteroid_field.tla -c 'Density=3' \
  --allow-deadlock --continue \
  --count-satisfying InvNeverTellMeTheOdds \
  --count-satisfying Escaped --verbose
```

The depth breakdown shows destruction starting early and escape requiring a long sequence of correct decisions — surviving asteroids, hiding in the cave, taking mynock damage, escaping the slug, then waiting for all TIE fighters to be destroyed before drifting onto a Star Destroyer's hull.

## Output

On success (`tla examples/counter.tla --allow-deadlock`):
```
Model checking complete. No errors found.

6 states generated, 6 distinct states found, 0 states left on queue.
  Reachable states: 6
  Transitions: 5
  Max depth: 6
  Time: 0.001s
```

On invariant violation, you get a counterexample trace with state diffs marking changed variables, followed by `States explored` and `Transitions` counts. On deadlock, a trace to the deadlock state with a suggestion to use `--allow-deadlock`. Parse errors show source locations, and undefined variables suggest similar names.

The line `N states generated, M distinct states found, K states left on queue.` is TLC's statistics line, with TLC's meaning, so tools that read TLC's output can read tla's:

- **generated**: every initial state and successor computed, including those that reach a state already found, each witness of an action that gives the same successor, and states outside the `CONSTRAINT`.
- **distinct**: the states kept, after `SYMMETRY` and `VIEW` deduplication; states outside the `CONSTRAINT` are not counted. A state that violates an invariant is counted.
- **left on queue**: the states kept but not yet explored when the search ended: 0 on a complete run; after a violation, a deadlock, or when `--max-states` or `--max-depth` stops the search, those still waiting.

It is printed after a complete run (also with `--continue`), a violation found by a step, a deadlock, a liveness violation and a limit. As in TLC, it is not printed when an initial state violates an invariant or a property. Unlike TLC, it is not printed after an evaluation error. With `TLA_ENGINE=inference`, an initial state that `Init` gives more than once is counted once, unless an invariant, a constraint, the `VIEW` or a property on the initial states reads a register or a statistic such as `TLCGet("generated")`, and a successor given by several witnesses of a nested `\E` is counted once. `--json` reports the same numbers as `states_generated`, `distinct_states` and `states_left_on_queue` in `stats`, also for the outcomes where the text line is not printed.

The exit status is TLC's for each outcome (12 invariant violation, 13 temporal property violation, 11 deadlock, 150 parse error, 151 cfg error, and so on); the [README](README.md#exit-status) lists them all.

## Counterexample Files

Two flags write a counterexample to disk when a check fails:

- `--trace-json FILE` writes the trace as a JSON array of `{"index", "action", "state"}` entries; `action` is `null` for the initial state. For a liveness violation it writes an object with the `property` and two such arrays, the `prefix`, which ends at the first state of the cycle, and the `cycle`; every `action` in them is `null`.
- `--save-counterexample FILE` writes an object with `spec_file`, `invariant`, `violated_invariant_index`, `vars` and a `trace` of `{"action", "state"}` entries. The two on the invariant are `null` for a trace that violates none; that of a property has its name as `property`. The trace of a liveness violation goes once around the cycle, back to its first state.

They write the trace that the run reports, also one that ends in a deadlock or an error. With `--continue` that is the first one recorded, of a property before that of an invariant, unless the run ends with another. A run without a trace, and a mode that checks none (`--sweep`, `--scenario`, `--validate`), says on standard error that no file is written.

`--replay FILE` loads a file written by `--save-counterexample` and steps through it in the TUI: `n`/`→`/`↓` next state, `p`/`←`/`↑` previous state, `e` opens the REPL, `f` switches to free exploration from the current state, `q` quits.

```bash
tla examples/counter_bug.tla --save-counterexample ce.json
tla examples/counter_bug.tla --replay ce.json
```

## State Graph Visualization

```bash
tla spec.tla --export-dot graph.dot
tla spec.tla --export-dot graph.dot --dot-mode full
dot -Tpng graph.dot -o graph.png
```

Four export modes are available via `--dot-mode`:

| Mode | Description |
|------|-------------|
| `clean` (default) | All nodes, no self-loops, parallel edges merged into single labeled edges |
| `full` | All nodes and all edges including self-loops, each edge separate |
| `trace` | Only counterexample trace nodes and edges (falls back to full if no trace) |
| `choices` | Trace path plus alternative transitions at each trace state; non-trace nodes shown dashed, alternative edges gray/dashed (falls back to full if no trace) |

Error states are highlighted in red. Trace edges are red and thick in all modes.
