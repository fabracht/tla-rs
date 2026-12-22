# Supported TLA+ Subset

tla-rs implements the Naturals, Integers, Sequences, FiniteSets, TLC and Bags standard modules, a Bits module, part of TLCExt (`AssertEq`, `TLCNoOp`, `TLCCache`, `Trace`, `TLCGetOrDefault`, `TLCGetAndSet`, `TLCModelValue`, `TLCDefer`), and the Toolbox module (`_TETrace`, `_TEPosition`). The Randomization and Json modules load, so a spec can extend them, but their operators are not supported. Reals and RealTime load with TLC's definitions, which TLC cannot evaluate either: their `Integers` operators and the variable `now` work, while `Real`'s members, `/`, `Infinity`, `RTnow` and `RTBound` fail as in TLC. The CommunityModules (`SequencesExt`, `FiniteSetsExt`, `Functions`, `Folds`, `BagsExt`, `Relation`, `Graphs`, `UndirectedGraphs`, `IOUtils`, `CSV` and the rest, except `Bitwise`) ship with tla-rs, so a spec can extend or instance them without copying their files; a file of the same name next to the spec takes precedence. The operators TLC computes only in Java (process execution, file I/O, CSV, CBOR, `ChiSquare`, GraphViz and SVG layout, `CausalOrder`) fail with `<Module>!<name> is not supported by tla-rs`. See [`SYNTAX_STATUS.md`](SYNTAX_STATUS.md) for the full operator-by-operator coverage table.

The supported operator categories: logic (`/\`, `\/`, `~`, `=>`), comparison, arithmetic, sets (`\in`, `\union`, `\intersect`, `SUBSET`, `UNION`), functions (`[x \in S |-> e]`, `[x \in S, y \in T |-> e]`, `f[x \in S] == e`, `f[a, b]`, `DOMAIN`, `EXCEPT`, `@@`), quantifiers (`\E`, `\A`, `CHOOSE`), records, tuples/sequences, `IF-THEN-ELSE`, `CASE`, `LET-IN`, primed variables, `UNCHANGED`, transitive closure, module instances (`INSTANCE` with qualified calls), and Unicode equivalents for the logical, comparison, set, quantifier, function and temporal operators (`⟨ ⟩`, `÷` and `≜` are not supported). Where tla-rs and TLC disagree on the same input, see [Known Differences from TLC](SYNTAX_STATUS.md#known-differences-from-tlc).

## Module Instances

Specs can use `INSTANCE` to import and compose modules. An excerpt of [`test_cases/should_pass/pingpong.tla`](test_cases/should_pass/pingpong.tla), which instantiates [`MChannel.tla`](test_cases/should_pass/MChannel.tla) once per direction:

```tla
CONSTANT NumberOfClients, NumberOfPings

VARIABLES server_to_client, client_to_server, num_pings_sent, num_pongs_received

ClientIds == 1..NumberOfClients

Data == [message: {"ping"}] \cup [message: {"pong"}]

ServerToClientChannel(Id) == INSTANCE MChannel WITH channels <- server_to_client
ClientToServerChannel(Id) == INSTANCE MChannel WITH channels <- client_to_server

ServerSendPing ==
   /\ num_pings_sent < NumberOfPings
   /\ \E client_id \in ClientIds:
      ServerToClientChannel(client_id)!Send([message |-> "ping"])
   /\ num_pings_sent' = num_pings_sent + 1
   /\ UNCHANGED<<client_to_server, num_pongs_received>>

Init ==
   /\ server_to_client = [client_id \in ClientIds |-> ServerToClientChannel(client_id)!InitValue]
   /\ client_to_server = [client_id \in ClientIds |-> ClientToServerChannel(client_id)!InitValue]
   /\ num_pings_sent = 0
   /\ num_pongs_received = 0
```

`tla test_cases/should_pass/pingpong.tla -c NumberOfClients=2 -c NumberOfPings=2 --allow-deadlock` explores 17 states.

Both static (`Alias == INSTANCE M WITH ...`) and parameterized (`Alias(p) == INSTANCE M WITH ...`) instances are supported, declared in the spec, in a module it extends, or in an instanced module (`Alias!J!Op`, `Alias(v)!J!Op`, `Alias(v)!Q(w)!Op`), each with the `WITH` and parameters of the instances around it applied. `Alias!Op` reaches every definition of `M`, including those `M` gets through `EXTENDS`. An operator passed as an argument to an instance operator, `Alias!Twice(Inc, 0)`, is the caller's `Inc` (or a `LAMBDA`, `LET` operator, operator parameter or `Alias!Inc`), applied inside `M` with the instance's substitutions unchanged. Library modules without Init/Next work as expected. The module file must be in the same directory as the spec, or the module written after the spec's own module in the spec's file, below its closing `====`, as TLC allows; a file of the same name next to the spec takes precedence.

## Spec Structure

```tla
---- MODULE Example ----
EXTENDS Naturals

CONSTANT N
VARIABLES x, y

Init == x = 0 /\ y = 0

Next ==
    \/ (x < N /\ x' = x + 1 /\ y' = y)
    \/ (y < N /\ x' = x /\ y' = y + 1)

TypeOK == x \in 0..N /\ y \in 0..N
Inv == x + y <= 2 * N
====
```

Without a cfg `INVARIANT`, invariants are detected by naming convention: definitions starting with `Inv`, `TypeOK`, or `NotSolved`, and `Inv` or `TypeOK` after a module prefix that is all capitals or ends in `_` (`TPTypeOK`, `M_Inv`), are checked. A cfg `INVARIANT` (`Spec.cfg` next to `Spec.tla` is loaded automatically, or `--config PATH`) replaces detection: only the definitions it names are checked.

The standard type-invariant idiom `vars \subseteq [f1: T1, f2: T2, ...]` (and the pointwise `r \in [f1: T1, ...]`) is checked structurally — the record-type set is never enumerated, so field types may be infinite, e.g. `queue: Seq(MsgId)`. Membership verifies that the value is a record with exactly those fields and that each field value belongs to its type set (recursively, so `SUBSET S`, `[D -> R]`, and `Seq(T)` field types all work).

## Limitations

By default `Nat` is enumerated as `0..100` and `Int` as `-100..100` (a quantifier, `CHOOSE` or assignment over them, or over a set built from them, sees only those values, with a warning). A set built from them, such as `{n \in Nat : P}`, keeps every element. Membership, `\cap`, `\cup`, `\`, `\subseteq`, `=`, `DOMAIN`, `IsFiniteSet` and `Cardinality` are not decided by those bounds: they are exact (`1000 \in Nat`, `Nat \cap {1000} = {1000}` and `Nat \subseteq Int` are TRUE, `IsFiniteSet(Nat)` is FALSE) or an error that names the infinite set (`Cardinality(Nat)`). With `--symbolic-integers` (CLI, the `SYMBOLIC_INTEGERS TRUE` cfg directive, or the MCP `check_spec` `symbolic_integers` field) the same holds and any attempt to enumerate them (`\A` or `\E` over `Nat` or `{x \in Nat : P}`, `CHOOSE x \in Nat`, `x \in Nat` in `Init`) errors loudly. Integers have 64 bits (TLC's have 32). Temporal operators `[]`, `<>`, `~>` are parsed but cannot be evaluated directly — a cfg `PROPERTY` (or `--check-liveness`) checks any temporal property over state predicates and `[][A]_v` / `<<A>>_v` steps by TLC's tableau method, `ENABLED` and `WF`/`SF` inside a `PROPERTY` included (`--liveness-engine legacy` selects the engine before 0.16, which checks only a few property shapes). Unbounded quantifiers (`\E x : P` without `\in S`) and `Seq(S)` enumeration are not supported. Recursive operators must be declared with `RECURSIVE`. User-defined postfix operators (`a^+ == ...`) do not parse. The cfg directives `ALIAS` and `POSTCONDITION` are ignored with a warning. The full list is in [Known Differences from TLC](SYNTAX_STATUS.md#known-differences-from-tlc).
