# Changelog

## [Unreleased]

### Changed

- In a spec with an `INSTANCE`, each evaluation of an operator call or `LET` whose argument reads the state first checks whether the body may prime it, and that check looked at the body of a nested call twice, so its cost doubled with each level of nesting: a chain of 22 calls took 27 s for 61 states. Each name is now looked at once per check. In the TLA+ Examples, `NanoBlockchain/MCNanoSmall` (3,003 states) takes 0.5 s, where it did not finish in 60 s.
- A costly expression that reads no state (a set filter or map, a `UNION`, a `CHOOSE`, a quantifier, an operator call) was evaluated again in every state and at every use, and a function definition `f[x \in S] == e` that reads no state again at every application (#585, #233). Its value is now kept for the run and reused wherever the names it reads have the same values (for a collection the very one, as comparing two by their members takes time in proportion to their size) and the operators it uses the same definitions, as TLC evaluates a constant definition once. A value found by enumerating the bounded `Nat` or `Int` is not kept, nor is that of a function at a point whose argument or value is large. In the TLA+ Examples, `ewd998/EWD998ChanID` (14 states) takes 0.6 s, `LoopInvariance/MCBinarySearch` (27,953 states) 2.1 s and `LeastCircularSubstring/MCLeastCircularSubstringMedium` (1,007,232 states) 23 s of CPU time; none finished in 60 s before. Verdicts and state counts do not change.
- `SUBSET` and `UNION` had SANY's old precedence range 10-13 and `DOMAIN` too, where SANY since tlaplus/tlaplus#892 (TLC 2026.12) gives `SUBSET` and `UNION` 8-8 and `DOMAIN` 9-9, as the TLA+ summary documents (#505). `SUBSET {1} \X {2}` and `UNION S ++ T` were precedence conflicts and `SUBSET 1 .. 3` failed with "type mismatch: expected Set, got Int"; they are now `SUBSET ({1} \X {2})`, `UNION (S ++ T)` and `SUBSET (1 .. 3)`, and `DOMAIN f \o g` is `DOMAIN (f \o g)`, as in current TLC. `SUBSET a \cup b`, `UNION a \ b`, `DOMAIN a .. b` and any other `SUBSET` or `UNION` followed by `\cup`, `\cap` or `\`, or `DOMAIN` by `..` or `...`, are now precedence conflicts, as in current TLC, where they were read as `(SUBSET a) \cup b`, as TLC 2026.10 and earlier read them: such a spec needs parentheses.
- A cycle of modules was reported in a different way depending on what closed it: "cyclic EXTENDS dependency: CA -> CB -> CA" through `EXTENDS`, and only "cyclic dependency loading module IA" through an `INSTANCE`, named or unnamed, also when the cycle passed through both (#225). Every cycle is now reported as "cyclic module dependency: IA -> IB -> IA", the modules in the order they import each other, the first repeated at the end, whichever keywords link them, and the `tla` CLI exits 150 for every cycle, as TLC does, where a cycle closed by `EXTENDS` or a named `INSTANCE` exited 75. A cycle through a module nested in another module's file is still reported without the nested module ("A -> A"). A user module is now parsed once per check, where each of the paths that load it (merging the declarations of extended and unnamed instanced modules, loading the extended definitions, resolving the named instances) parsed it again; the parses are dropped when the check ends, so a long-running MCP server does not keep them; what a spec checks to does not change.
- The `tla` CLI exited 1 for every failure, so a tool that reads TLC's verdict from the exit status, such as the TLA+ arena, could not tell a violation from an error (#514). It now exits with TLC's statuses: 10 for an `ASSUME` that is FALSE or fails, 11 for a deadlock, 12 for an invariant violation, 13 for a temporal property violation (liveness, a `PROPERTY` action part or initial-state predicate, `--check-refinement`), 14 for an `Assert` that fails on a transition (in `Next`, a `CONSTRAINT`, `ACTION_CONSTRAINT`, `VIEW` or `PROPERTY` action part, or an invariant of a successor outside the `CONSTRAINT`), 75 for an evaluation error during the search, 76 for one in an invariant on an explored state past the initial states, 150 when the spec, a module or a definition it uses does not parse, 151 for a cfg error (including a constant without a value, and no initial predicate, also a `SPECIFICATION` whose initial conjunct is `FALSE`, or missing or `TRUE` in a spec with variables), and 255 for other errors (any evaluation error while checking liveness, including a failed `Assert`, where TLC exits 14 for some; an invalid `SYMMETRY`, no initial states). An invalid command line, a `--max-states` or `--max-depth` limit reached without a violation, and a failed `--scenario`, `--sweep`, `--replay` or `--present` run still exit 1; `--continue` exits 12 or 13 when it found violations, where TLC `-continue` exits 0. Scripts that test for exit status 1 need updating; the MCP server and the WebAssembly API are unchanged. The README lists the statuses.
- The `tla` CLI stopped at 1,000,000 states and depth 100 by default, so a model larger or deeper than that was reported as a limit reached where TLC completes (#516). It now explores without limits, as TLC does, unless `--max-states`, `--max-depth` or `--quick` (10,000 states) is given; a large model can then use as much memory and time as it needs, as in TLC. The MCP server's `check_spec` still requires `max_states`, `max_depth` and `max_seconds`, and the WebAssembly API keeps its defaults of 1,000,000 states and depth 100. In the library, `CheckerConfig::max_states` and `max_depth` are now `Option<usize>` (`None` for no limit); `CheckerConfig::default` still sets 1,000,000 and 100. Liveness under `SYMMETRY` still checks the graph expanded by the symmetry group only up to 1,000,000 states when no `--max-states` is given. Over that budget (the group's order times the representative states, or the expanded graph), or with a `VIEW`, liveness used to be checked on the representative states with a warning, which could report a violation that does not exist (a property stated per element of a symmetric set) or pass a property TLC finds violated (one naming a particular element, as through `CHOOSE`), and the MCP server, which shows no warnings, returned that verdict as is. The liveness properties are now not checked there: the CLI reports a liveness error naming the first property and the reason, and exits 255 (`--json` status `liveness_error`, MCP `error` with phase `liveness`); a spec with fairness but no liveness property still passes. `CheckResult::MaxStatesExceeded` and `MaxDepthExceeded` now carry the `limit` that was reached. Conformance case LS5 (30,006 states, deeper than 100) now agrees with TLC.

### Added

- The positional subexpression selectors did not parse (`Inv1 == Inv!1`: "unexpected integer `1`"), so a spec using them could not be checked, such as the TLA+ Examples MCPaxos, whose cfg checks `Inv1 == Inv!1` ... `Inv4 == Inv!4` (#551). `Op!n`, `Op!<<` and `Op!>>` now select the operands SANY numbers: the items of a `/\` or `\/` bullet list, each operand of an infix or prefix operator, grouped by SANY's precedence ranges (`a /\ b /\ c` is `(a /\ b) /\ c`, `-4 * 2` is `-(4 * 2)`; user-defined `&`, `|`, `$` and `\circ` included), the arguments of an operator call, also in the prefix form of an infix operator (`&(a, b)`) and through an instance (`I!Op(a, b)`, `I!+(a, b)`), `IF`'s three parts, a `CASE` arm's guard and value, a `LET`'s body, the bound sets of a quantifier, `CHOOSE`, set comprehension or function constructor, the parts of a function application, record access, set, tuple, record, `[S -> T]`, `[A]_v` and `WF_v(A)`; `Op!(e1, ..., ek)` selects the body of a binder with the bound names replaced, and `Op!lab` the expression labeled `lab`. They combine (`Op(1)!2!1`) and apply to a definition of the module or a `LET`, one the module extends, and an operator of an instance (`I!Op!1`), anywhere an expression is. A selector SANY rejects (an operand that does not exist, one of a variable, constant or literal, the guard of `OTHER`, an `EXCEPT` past its function, an unknown label, a `!(...)` with the wrong number of arguments) makes the definition using it fail, as other definitions that do not parse do. A label that is the operand of an infix operator (`P /\ lab :: Q`) is now found by `Op!lab`. A chain `S \X T \X U` is one operator with three operands, as in SANY; the arms after a `CASE` arm whose value is a `CASE` without parentheses belong to the inner `CASE`; `!>>` needs an operator with exactly two operands; a tuple binder `<<p, q>> \in S` binds two names for `!(e1, e2)`; the selected part keeps the scope of its definition, so a definition written after it does not capture its parameters or bound names; and an instanced module may select from its own instances (`B!Op!2` in a module instanced by the root). MCPaxos now finishes with TLC's 25 distinct states, and conformance case SX1 now agrees with TLC. `!@` and a label through an instance (`I!Op!lab`) are not supported.
- `TLCGet("config")` failed with `TLCGet: unknown key "config"`. It is now a record with TLC's `mode` (`"bfs"`), `worker` (`1`) and `deadlock` (`FALSE` under `CHECK_DEADLOCK FALSE` or `--allow-deadlock`, in every mode: checking, `--validate`, scenarios, replay, the interactive and presentation modes, the MCP tools and the WebAssembly explorer), as for TLC's single-worker breadth-first search; TLC's `install`, `seed` and `fingerprint` fields, which depend on its installation and run, are absent. The TLA+ Examples MCDieHardest, whose extended module `DieHardest` asserts `TLCGet("config").mode = "bfs"` in an ASSUME that tla-rs now evaluates, still finds its violation.
- `EXTENDS` or `INSTANCE` of a CommunityModules module (`SequencesExt`, `FiniteSetsExt`, `Functions`, `Folds`, `BagsExt`, `Relation`, `Graphs`, `UndirectedGraphs`, `IOUtils`, `CSV`, ...) failed with "module ... not found" unless its file sat next to the spec, where TLC loads it from CommunityModules' `modules.jar` (#221). tla-rs now ships the CommunityModules as published (MIT, `src/community_modules/LICENSE`), the theorem modules among them, but not `Bitwise`, whose infix definitions do not parse; a file of the same name next to the spec or on the search path still takes precedence, and an `INSTANCE` or `EXTENDS` in a module, the root or one it loads, of a module nested in it reads the nested module, never a file or the shipped copy. `FoldSet`, `FoldFunction`, `FoldFunctionOnSet`, `FoldSeq` and `FoldBag` now fold in the order of TLC's Java overrides (with a non-commutative operator the module definitions gave another value), `SetToSeq` is native (its definition enumerated every function from `1..n` to the set, so it ran out of memory for a few elements), `Contains` evaluates both arguments, as TLC does, and `DyadicRationals`' `Reduce` divides by the greatest common divisor as TLC's override does (the module's definition searched every divisor up to the denominator and failed on a zero or negative numerator or denominator); these apply to a copy next to the spec too. The operators TLC computes only in Java fail with "<Module>!<name> is not supported by tla-rs" instead of returning their placeholder definitions (`TRUE`, an unbounded `CHOOSE`): the process, file and serialization operators of `IOUtils`, every `CSV` and `CBOR` operator, `ChiSquare`, `DotDiGraph`, `SVGElemToString`, `NodeOfRingNetwork`, `NodesOfDirectedMultiGraph`, `PointOnLine` and `CausalOrder`. Conformance cases BG1, CMP81Fold, DyrReduce1, FzLivePredErrorVerdict, FzViewAPropTrace, FzViewInitInvTrace, PH2, PredIntRange, SJ4, ST1 and US1 now agree with TLC.
- CommunityModules operators that TLC evaluates through the Java overrides in CommunityModules' `modules.jar`, because their TLA+ definitions enumerate `Seq(S)`, `[STRING -> STRING]` or `Int`, failed in tla-rs even with the module files next to the spec ("Seq(S) cannot be enumerated", "cannot enumerate the infinite set STRING") (#221). They are now evaluated natively, as the overrides compute them, when defined in a module named `Graphs` (`SimplePath`, `AreConnectedIn`, `IsStronglyConnected`), `UndirectedGraphs` (`SimplePath`, `AreConnectedIn`, `ConnectedComponents`) or `IOUtils` (`IOEnv`, the record of the process environment variables, read once per run; `atoi`, a 32-bit integer written with an optional sign and the decimal digits of any script `Integer.parseInt` accepts). A graph argument must be a record with set fields `node` and `edge`; edges that are not a pair of nodes are ignored, and a node or endpoint that cannot be compared with the nodes is an error where TLC reads it (`AreConnectedIn` with an argument that is not a node, or with equal arguments, and `IsStronglyConnected` of a graph without nodes do not read the edges), as in TLC. A definition of the same name in a module of another name keeps its TLA+ meaning. The TLA+ Examples YoYoAllGraphs and MCEWD687a now finish with TLC's 26731 and 18028 states; TestGraphs finds TLC's 2590 states and then stops at its `Refinement` property, which needs ENABLED over an instance's variables (#533).
- `TLCExt`'s `Trace`, `TLCGetOrDefault`, `TLCGetAndSet`, `TLCModelValue` and `TLCDefer` failed with "TLCExt!<name> is not supported by tla-rs" (#220). They now have TLC's values, as TLC's Java overrides give them in any module named `TLCExt`: `Trace` is the sequence of states, each a record of the variables, from an initial state to the current one along the path the search reached it by (in the next-state relation the state expanded, in an invariant the state checked, also through an operator of an `INSTANCE`; in `Init` it fails until every variable is assigned, as in TLC, under both engines); the path is built only when `Trace` is evaluated; `TLCGetOrDefault(key, d)` is the register `key` or `d`, and fails for a negative `key` as in TLC; `TLCGetAndSet` returns the old value and stores `Op(old, val)`; `TLCModelValue(str)` is the model value named `str`; `TLCDefer(e)` is `TRUE` and never evaluates `e`, as TLC's model checking does. `TLCSet` and `TLCGet` take registers named by a string that starts with `s:`, as TLC does. A spec that does not load `TLCExt` pays nothing for `Trace`; one that loads it keeps a copy of each state the search stores, which `Trace` reads. `Trace` is always the whole path, where TLC 2026.10 sometimes leaves states out of it (in a `CONSTRAINT` or `ACTION_CONSTRAINT` past the second step, and in the invariants of a state outside the `CONSTRAINT`: on the TLA+ Examples EWD998ChanID_shiviz with a `CONSTRAINT` it leaves out the predecessor in all 21 such states of 260); a fairness action of the `SPECIFICATION` reads it at the state it is evaluated at, as in the state search; evaluating it under `SYMMETRY` fails with "TLCExt!Trace cannot be used with SYMMETRY", because tla-rs evaluates the stored representative where TLC evaluates the state it reached, so no path could both end at the evaluated state and start in an initial state (a spec under `SYMMETRY` that never evaluates it runs as before); in the next state (`Op'`) it ends with the next state after the current one, as in TLC; with a `VIEW` it is the path through the states kept, which is untested against TLC (TLC does not finish such a run). `Trace` and `TLCGetOrDefault` in a temporal property are rejected, as `TLCGet` is. `PickSuccessor`, `TLCFP`, `AssertError`, `CounterExample`, `ToTrace` and `TLCEvalDefinition` are still not supported.
- `EXTENDS Randomization`, `Json` or `Toolbox` failed with "module ... not found", where TLC loads them from tla2tools.jar (#227). tla-rs now ships them as it ships `TLCExt`: a spec that extends them without calling their operators is checked, the Toolbox operators keep TLC's definitions, and the operators TLC computes in Java (`RandomSubset`, `RandomSetOfSubsets`, every Json operator) fail with "<Module>!<name> is not supported by tla-rs" when evaluated, as does `TestRandomSetOfSubsets`, which calls `RandomSetOfSubsets`. A file of the same name next to the spec still takes precedence. The TLA+ Examples SpanTreeTest4Nodes, which extends Randomization, now finishes with TLC's 3984 states.
- `EXTENDS Reals` or `RealTime` failed with "module ... not found", where TLC loads them from tla2tools.jar (#227). tla-rs now ships TLC's texts of both, which TLC evaluates as written: a spec that extends them keeps the `Integers` operators and checks with TLC's state counts; `Real` is the string `"Reals"`, so `x \in Real` fails, and `a / b`, defined as `CHOOSE m \in Real : m * b = a`, fails for every `a` and `b` (`4 / 2` included) instead of computing integer division, without the integer-division warning; `Infinity` fails as an unbounded `CHOOSE`; RealTime's `now` is a variable that `Init` must assign and that a spec may declare again, as TLC accepts with a warning; `RTnow` in a `SPECIFICATION` is a cfg error (a second next-state relation) and `RTBound` fails on `\EE`, as in TLC. A spec that defines `/` itself, which did not parse, now uses its definition; in a spec that defines `/` anywhere, a `/` that no definition reaches (before the definition, outside the `LET` that defines it, outside the nested module that defines it, or in any module the spec loads through `EXTENDS` or any `INSTANCE`, named or parameterized included, while another module defines `/`) is a parse error, as in SANY ("Could not find declaration or definition of symbol '/'"), never integer division. A nested module that extends `Reals` has the Reals `/` in its own scope. A root that extends `Reals` and also defines `/` uses its own definition, where SANY rejects it as already defined. `/` in a spec that does not extend `Reals` is still integer division with a warning. Conformance cases RL1 and RL3, which agreed with TLC only because the missing module also exits 75, now fail where TLC fails, on `/` and `Infinity`, and RL1's `ASSUME Real = "Reals" /\ Len(Real) = 5` holds as in TLC.
- `EXTENDS TLCExt` failed with "module TLCExt not found", where TLC loads it from tla2tools.jar (#220). tla-rs now ships the module: `AssertEq`, `TLCNoOp` and `TLCCache` have TLC's values (`TLCCache` evaluates its expression at every reference, where TLC caches a constant-level expression per value of the closure and a state-level one per state and value of the closure), and the other operators (`Trace`, `TLCGetOrDefault`, `TLCGetAndSet`, `TLCModelValue`, `TLCDefer`, `PickSuccessor`, `TLCFP`, `AssertError`, `CounterExample`, `ToTrace`, `TLCEvalDefinition`) fail with "TLCExt!<name> is not supported by tla-rs" when evaluated. A `TLCExt.tla` next to the spec still takes precedence. The TLA+ Examples EWD840_json, which extends it, now finishes with TLC's 1566 states.
- The CLI prints TLC's statistics line, `N states generated, M distinct states found, K states left on queue.`, with TLC's meaning, so tools that read state counts from TLC's output, such as the TLA+ arena, can read tla's (#515). Generated counts every initial state and successor computed, duplicates and states outside the `CONSTRAINT` included; distinct counts the states kept after `SYMMETRY` and `VIEW`; left on queue counts the states not yet explored when the search stopped. It follows a complete run, a violation found by a step, a deadlock, a liveness violation and a `--max-states` or `--max-depth` stop, and is not printed when an initial state violates an invariant or property, as in TLC, nor after an evaluation error, where TLC prints it. `--json` gains `states_generated`, `distinct_states` and `states_left_on_queue` in `stats`. The `Reachable states` and `Transitions` lines are unchanged; MCP output is unchanged.
- Without `--symbolic-integers`, `Nat` is enumerated as `0..100` and `Int` as `-100..100`, with no sign of it (#226). A run now warns once, on stderr (also with `--json`) and in the MCP `check_spec` warnings, when `Nat` or `Int` is enumerated (a quantifier, `CHOOSE` or set construction over it), where TLC treats it as infinite and rejects enumerating it, pointing at `--symbolic-integers` (cfg `SYMBOLIC_INTEGERS TRUE`). Verdicts and state counts do not change. Membership in `Nat` and `Int` is exact (#600, under Fixed).

### Fixed

- The operators of `Bags` took elements that cannot be compared for different ones (#743): `SetToBag({0}) (+) SetToBag({"a"})`, `(-)`, `\sqsubseteq`, `BagIn`, `CopiesIn`, `BagUnion` and `BagOfAll` are now an error there, as in TLC and as for `\in`. A count that is no integer was taken for 0 (#440); adding, subtracting or comparing one is now an error, and `BagOfAll`, `BagUnion` and `CopiesIn` keep one they do not add. `SubBag` of a function that is not a bag is an error. A sum of counts beyond 64 bits wrapped around and is an error too, and `BagOfAll` accepts the name of an operator, not only a `LAMBDA` (#665).
- A name was looked up where an operator or argument is used, not where it is written, so another thing of that name could take its place, giving wrong state counts and false violations. An operator passed to one of an extended module read the name that operator binds: with `Apply(F(_)) == \E y \in {7} : F(1)`, a passed operator that uses a definition `y`, or a `y` bound around the call, gave 1 state where TLC finds 3 (#574). A `LAMBDA` or `LET` operator passed to an operator of an instance read the names of that operator the same way: `K!Op(LAMBDA q : K!Op(LAMBDA r : x' = q * 10 + r))` with `Op(F(_)) == \E y \in {1, 2} : LET g(a) == a + y IN F(g(0))` gave 3 states where TLC finds 5. `UNCHANGED y`, `y'` and a `PROPERTY` under `\E y \in S` took a later definition `y` for the bound one (3 states where TLC finds 7) (#588, #389). The operator of a `LET` stayed defined after it, in place of a `RECURSIVE` operator of that name, which failed with "variable(s) not assigned in action" (#589). The cfg's `CONSTANT Base <- D` gave an operator `F(D) == Base + D` its own parameter (#333). An instance's `\E v` inside a `LET v` failed with "undefined variable `v'`" in the inference engine (#513). An argument of a recursive action that uses a `LET` operator, such as `g(v)`, was evaluated with the names of the inner call. The `WITH` of a `LET M == INSTANCE ...` could not read a `LAMBDA` parameter, nor a parameter of an action ("undefined variable `k`") (#495), took a definition that its module makes later for a parameter of that name when the module is itself instanced (#722), and, when it held another such instance, read the names of the first instance's module. Nor could it call an operator parameter (`G(q(_)) == LET M == INSTANCE P WITH c <- q(4) IN M!Val(1)` gave "undefined variable `q`"), and an instance in the `WITH` of an instance with parameters, as in `LET M(p) == INSTANCE P WITH c <- LET N == INSTANCE P WITH c <- p IN N!Val(q) IN M(10)!Val(1)`, read a `p` of the instanced module for the instance's own (2 where TLC gives 11). A path through such an instance (`J!N!Val`) read the names at its use, which could give a false pass. A property that takes a parameter or a quantified variable to such an instance (`R(k) == LET J == INSTANCE Act WITH c <- k IN J!Sp` with `PROPERTY P` and `P == R(1)`) stopped with "undefined variable `k`". An instance argument with a `LET` operator (`J(LET K(a) == a + 1 IN K(x))!A` with `J(c) == INSTANCE Q WITH c <- LET M == INSTANCE P WITH d <- c IN M!V(1)`) gave "undefined variable `c`" where `Q` passes its `c` to another instance. A `LET` value that has no value, or that reads an `x'` not assigned yet, was an error beside such an instance, also where nothing reads it. Bound names, parameters and `LET` names that something else in the spec could be taken for are now kept apart. Messages and traces show the names as written, also where an error message showed an internal one such as `g$$7(0)'`.
- A spec whose `Init` no state satisfies, such as `Init == x \in {}`, failed with "no initial states found" (exit 255), where TLC completes with 0 states (#424). It has no behavior, so every property holds: the check now passes, warns, in a module with variables, that no state satisfies `Init` (the CLI on stderr, the MCP server and the WebAssembly binding in `warnings`), and evaluates the `POSTCONDITION`. It is still an error with `TLA_ENGINE=inference`, which can miss initial states, when `Nat` or `Int` was enumerated up to a bound, and when `Init` reads no variable, which TLC refuses. A `SPECIFICATION` with a named constant conjunct that is FALSE, also in a nested conjunction, of a named instance (`I!Sane`) or in what the cfg replaces a conjunct by, is the error TLC gives: "the spec is trivially false because Sane is false".
- A cfg value for a variable, such as `CONSTANT x = 99`, was given to the variable, so `Init` found no state. It is now ignored, as in TLC, with a warning (#552).
- `S \cap T` and `S \ T` treated values TLA+ does not say how to compare as different (#581, #715, #726): `{1, "a"} \cap {1} = {1}`, `{1, 2} \ {"a"} = {1, 2}` and `1 \in {y \in {"a", 1} \cap {1} : P}` were TRUE. Each element of `S` is now tested as `\in` tests it, so an element that is not in `T` and cannot be compared with a member of `T` is an error, as in TLC. A difference between comparable values still settles it: `{<<1, "a">>} \cap {<<2, 3>>}` is `{}`. So does a member that equals the element, wherever TLC's order puts it: `{1} \cap {"a", 1}` is `{1}`.
- Membership in `Nat \ {u \in {1, 2} : u = "a"}` was FALSE for a value that is not in `Nat`. It is now the error of the filter, as in TLC (#740). An element of `Nat \ {"a"}`, or of another set made of `Nat` or `Int` with `\cap` or `\`, is now compared with the strings and other values in it also where the set was built before: `LET S == Nat \ {"a"} IN 1 \in S` was TRUE and is an error. So is an integer that is not in `Nat \cup {"a"}`: `-1 \in S` for that set `S`, `{-1} \ S` and `{-1} \cap S` had a value. So is a value that is no integer: `"b" \in S` was FALSE where `S` was built before, and `{"b"} \ S` was `{"b"}`.
- `TLCGet("stats")` failed with `TLCGet: unknown key "stats"`. It is now a record with TLC's fields `distinct`, `generated`, `initial`, `queue`, `diameter`, `duration` and `worker`, in postconditions, invariants, actions and `ASSUME`.
- The statistics of `TLCGet` were left over from the search before in an `ASSUME` of the next one, in a `--sweep` and in the MCP server, so `ASSUME TLCGet("distinct") = 0` failed there. `TLCGet("diameter")` was 0 in an `ASSUME` and is 1, as in TLC. `TLCGet("generated")` in an initial state left out the equal states `Init` had generated before it.
- `--sweep` exited 0 and showed a normal row for a value whose run found an invariant, property, liveness or deadlock violation, unless `--continue` was given, or failed to evaluate a liveness property. It now says what failed below the row and exits 1.
- After a violation in an initial state, "states generated" counts the states up to that one, as in TLC, where it counted all initial states, and the maximum depth is 1, where it was 0 for a `PROPERTY`.
- A cfg `POSTCONDITION` was ignored with a warning, so a run whose postcondition fails passed (#433), and the plural `POSTCONDITIONS` was a cfg error. Postconditions are now evaluated after the search, in order, with the final `TLCGet` statistics and `TLCSet` registers. The first that is FALSE or cannot be evaluated fails the run with exit status 10, `"status": "postcondition_violation"` in `--json` and the outcome `postcondition_violation` of the MCP `check_spec`, whose `schema_version` is now `"3"`. After a violation the status stays that of the violation and the failed postcondition is reported beside it. They are not evaluated when the search stops at a limit or at an evaluation error. As in TLC, a postcondition that is a constant expression, undefined or takes parameters is an error (exit status 255).
- `x \in a..b` listed the interval to test one integer. It now compares the bounds: 3,000 states with the invariant `x \in 0..3000` take 69 million instructions instead of 2,072.
- Membership in a filter over a product, `<<1, 1>> \in {s \in {1} \X {1, 2} : 1 \div (2 - s[2]) = 1}`, evaluated the predicate at every element and failed with a division by zero, where TLC tests only the element asked for, also when the product is the branch an `IF` takes. Membership in a filter over an `IF` with one branch that is not listed, `1 \in {s \in IF c THEN {1, 2} ELSE Nat : 1 \div (2 - s) = 1}`, tested only that element also when `c` holds, and missed the error of the predicate at 2, which TLC reports. So did a filter over such a filter. A filter over a set whose definition leads to itself (`RECURSIVE S`, `S == IF x = 0 THEN S ELSE Nat`) is now an error; it did not finish.
- A tuple of bound names matched values that are not a tuple of its length (#664): in `\E <<p, q>> \in S : P`, `\A`, `CHOOSE` and `{<<p, q>> \in S : P}` a longer tuple bound its first elements, and a shorter one, a function on another domain, a string or a number matched when the unbound names were not read. So `\E <<p, q>> \in {<<0, 2, 3>>} : p = 0` held, `Next == \E <<p, q>> \in {<<1, 2, 3>>} : x' = p /\ y' = q` took a step, and `CHOOSE <<p, q>> \in {<<1, 2, 3>>, <<4, 5>>} : TRUE` was `<<1, 2, 3>>`. Only the pairs in `S` are bound now, as *Specifying Systems* defines these forms (pages 294 to 301), in invariants, actions, `ENABLED`, fairness, temporal properties and scenarios. TLC reports an error for some of them; in a set filter, TLC v1.8.0 (rev 7c00e6c) passes over a tuple of another length, as here, and TLC 2026.10.03 (rev 1813307) does not. A member that cannot be compared with a pair (a string, a number, a set, a record with two fields) is an error, as in TLC. `{e : <<p, q>> \in S}` and `[<<p, q>> \in S |-> e]`, which range over every member of `S`, are an error for a member that is not a pair, the function where it is evaluated at that member, as in TLC. None of these is an error when another bound of the same expression is empty: `\E <<p, q>> \in {5}, r \in {} : P` is FALSE. A pair written as a function, `[k \in {1, 2} |-> 0]`, still matches.
- A comparison or membership test with a part TLA+ does not specify, such as `1 = "a"`, and no difference between comparable values that settles it, was FALSE when another part of it was of comparable kinds (#491): `{1, "a"} = {1}`, `{1, "a"} \subseteq {1}`, `{{1}, {"a"}} = {{2}, {"b"}}`, `<<1, 2>> \in {<<3, 4>>, <<1, "a">>}` and `"a" \in Nat \cup {"b"}` are now an error, as in TLC. A comparison that a difference between comparable values settles is still FALSE, also where TLC reports an error first. That includes an inclusion with a member that is certainly outside the set after one that cannot be compared: `{TRUE, -1} \subseteq Nat` was an error and is FALSE. Conformance cases SN21 and SN22 now agree with TLC.
- Comparing a record with a tuple or function that has another number of elements was an error when the record was on the left (`[a |-> 1, b |-> 2, c |-> 3] = <<1, 2>>`) and FALSE when it was on the right. It is FALSE both ways, as in TLC.
- A module written inside another was read as part of it: its definitions, declarations, `ASSUME`s and imports were visible in the enclosing module, where TLC reports "Unknown operator" (#605), and a named `INSTANCE` of it failed with "instance I not found" or "missing constant values" (#668, #323). It is now a module of its own, which sees what is declared before it and is reached by `INSTANCE N` or `EXTENDS N` after it, also through an `EXTENDS` of the module around it, with `WITH` substitutions, parameters, in a `LET` and as a refinement `PROPERTY`. A nested module that defines a name again is an error, as in SANY. A cfg `Op <- [Base] Def` can name a module that only an unused nested module imports. A cfg `Op <- Def` applies in a nested module that takes `Op` from around it, not in one that defines or extends another `Op`.
- A name that an unnamed `INSTANCE` brings in could be used before it: `Early == Foo` followed by `INSTANCE M4` was checked with `M4`'s `Foo`, where TLC reports "Unknown operator: `Foo'" (#605). A definition, `ASSUME` or `WITH` that uses such a name before the `INSTANCE` is now an error with its location, in the root and in the modules it extends or instances.
- A `LOCAL` definition of a module could be used in the module that instances it without a name, where TLC reports "Unknown operator". It is now an error there too.
- In `P(D) == INSTANCE N WITH c <- D` followed by an unnamed `INSTANCE` of a module that defines `D`, the `WITH` used that definition instead of the parameter.
- A named instance declared in a module instanced without a name was not found where that `INSTANCE` is: with `L == INSTANCE Leaf WITH ...` in `Mid` and `INSTANCE Mid WITH ...`, `L!Val` failed with "instance L not found" (#592). It now resolves, with the substitutions of both, and so does a path through it (`L!K!Val`), also when that `INSTANCE` is `LOCAL`. When a module imports `Node` and also declares `P(k) == INSTANCE Node WITH ...`, a named instance that `Node` declares had the substitutions of the import inside `P(k)!Op`, so an invariant over it could pass or fail wrongly; it now has those of `P(k)`.
- With a cfg substitution scoped to a module (`Set <- [Base] Def`), `L!J!Set` through a `LET L == INSTANCE Holder`, where `Holder` declares `J == INSTANCE Base`, showed the replacement; it is now the written `Set`, as in TLC, while a use of `J!Set` in `Holder` still sees the replacement (#558).
- `ENABLED`, `WF` or `SF` over an instance a `LET` declares in an instanced module was evaluated over what the instance maps the module's variables to, not over the module's own variables, so with `r <- 0` the formula `ENABLED (LET J == INSTANCE AbsT WITH y <- q, w <- r IN ENABLED J!ANext)` was false where TLC finds it true, and `ENABLED (q' = q /\ (LET J == ... IN ~ENABLED J!ANext))` passed where TLC reports the invariant violated (#641). It now binds the module's variables, as an instance declared outside a `LET` does, and a `PROPERTY` that reaches such an instance is checked instead of refused ("... through an instance a LET declares, which tla-rs does not support yet"). TLC evaluates `LET J == ... IN ENABLED J!ANext` with the substitutions first under `INVARIANT` or `[]`, and gives the opposite answer for the same formula as a `PROPERTY` checked in the initial states: tla-rs gives the second in both (CONFORMANCE.md).
- An argument that is a function constructor and mentions a name spelled like the parameter it is passed for was taken for a recursive function: with `Sum(f) == f[1] + f[2]` and `Plus(f) == Sum([i \in 1..2 |-> f[i] + 1])`, `Plus(x)` did not finish, and `Store(ts) == x' = ts` called as `Store([p \in 1..2 |-> (ts[p] + 1) % 3])` lost successors, so an action found 1 state where TLC finds 3. The parameter now gets another name in such a call. A `LAMBDA` or other operator argument that calls a `LET` operator or a parameter with the name of one in the operator it is passed to no longer takes the inner one for it, which gave an undefined variable, a stack overflow or a wrong value: with `Op(G(_), m) == G(m)` and `Oq(G(_), m) == LET a(i) == m IN G(a(1))`, `Oq(LAMBDA u : Op(LAMBDA v : u, 7), k)` was `7` and is `k`. A `LET` operator passed by name (`LET b(k) == a + k IN Apply(b, 5)` with `Apply(a(_), n) == a(n)`) no longer reads the parameter it is passed for.
- A `SPECIFICATION` whose fairness is a disjunction, `WF_v(A) \/ WF_v(B)`, or a disjunction with another temporal formula or under `\A`, was checked as if every disjunct held, so a liveness property could pass on a behavior the specification allows, under both liveness engines (#616). Such a conjunct is now one assumption, which a single disjunct satisfies. The tableau engine applies it; the legacy engine cannot, so it warns that a violation it reports may be one the assumption excludes.
- Fairness written behind an operator with a parameter (`Fair(vars)`), or in a `LET`, was dropped from the `SPECIFICATION`, so a property that needs it was reported violated (#434). Fairness of an instance (`I!Fair(v)`, `J(1)!Fair(v)`) failed with "temporal operator WF_vars (weak fairness) reached eval". All are now applied; the legacy engine still rejects the fairness of an instance that maps variables to expressions.
- A fairness conjunct written as a `RECURSIVE` operator (`Fair(k) == IF k = 0 THEN WF_x(Next) ELSE Fair(k - 1)`) was rejected by the tableau engine ("an action formula must appear as `[][A]_v`") and dropped by the legacy engine (#404). The operator is now expanded once the constants are known, following the branch each constant `IF` selects, so one that calls itself several times is as large as its recursion; past 256 nested calls or 2,000,000 nodes it is reported as too deep or too large. The tableau engine did not finish on a `PROPERTY` written the same way (#402); it now checks it. The legacy engine expands both branches in a `PROPERTY`, and reports one that grows past 500,000 nodes. This includes an operator declared in a `LET`, also when it reaches itself through a quantifier, another operator or a nested `LET`. The names an operator binds are kept apart from those around its call, so `\A i \in {2} : LET S(k) == <>(x = k + i) IN AllOf(S)` with `AllOf(P(_)) == \A i \in 1..2 : P(i)` no longer takes the `i` of `AllOf` for that of `S`, which gave false passes and false violations.
- A quantifier around a temporal formula in a `PROPERTY` was rejected ("must range over a set that does not depend on the state") when the set calls an operator with a parameter or bound name spelled like a state variable, such as `Up(x) == 1..x` of an extended module, or an operator of an instance with parameters (`I(1)!Nodes`). Such a set is constant and is now accepted. One that reads a state variable is still an error.
- A temporal conjunct of the specification that tla-rs cannot translate, such as a `CASE` with a fairness condition in a branch, a formula that reads `TLCGet` or a quantifier over a set that depends on the state (`\A i \in 0..x : <>P`), is now an error under both engines that names the conjunct and the reason; the legacy engine ignored it, and the tableau engine named a `PROPERTY` or an undefined variable. It is one only when a liveness property is checked. The fairness and the other assumptions are no longer evaluated in a run that checks only safety properties, as in TLC.
- Without a cfg, a temporal conjunct of `Spec` that is a disjunction was checked as if each disjunct were a property of its own, so one that holds was reported violated (#620). In the same mode `[]<>[]P` was checked as `[]P` and `[]<><<A>>_v` as `<<A>>_v`, and a conjunct with `=>`, `~`, `<=>`, `IF` or `\E` around other temporal formulas, or one named through an operator with a parameter, an extended module or a named instance (`I!Live`), was not checked at all. Each of these is now checked whole, and the legacy engine reports the ones it has no form for; one whose operators cannot be expanded gives a warning. A conjunct that holds a fairness condition, such as `WF_v(A) \/ WF_v(B)`, is an assumption. A conjunct `[]P` with `P` a state predicate is still not checked in this mode.
- Without a cfg that defines the behavior (`SPECIFICATION` or `INIT`/`NEXT`), the fairness of every definition whose name ends in `Spec` was assumed together, so with `Spec == Init /\ [][Next]_x` and `RefinedSpec == Init /\ [][Next]_x /\ WF_x(Next)` in one module a property that needs the fairness passed. A run has one behavior, so its temporal conjuncts now come from one definition: `Spec`, or else the only definition with a temporal formula and a name that ends in `Spec`; with several of those that differ and no `Spec`, none is applied. A definition that is only an operator of an instance (`RefinedSpec == A!Spec`), also through other names, is not taken unless it is called `Spec`, and one that the cfg lists under `PROPERTY` never is, not even `Spec`: a formula that is checked is not assumed. The conjuncts of the others are neither assumed nor checked as properties, and one warning names those definitions and says to choose with `SPECIFICATION`. One that the cfg lists under `PROPERTY` is checked whole, its `WF`/`SF` included, where they were assumed.
- The bound that `Nat` and `Int` are enumerated within still decided set operators, inclusion and equality (#654). `Nat \cap {1000}` was `{}`, `1000 \in ({n \in Nat : n > 5} \cup {0})` was FALSE, `{1000} \ Int` was `{1000}`, `1000 \in <<{n \in Nat : n > 5}>>[1]` was FALSE, and `Nat = 0..100`, `Nat \subseteq 0..100`, `IsFiniteSet(Nat)` and `DOMAIN [n \in Nat |-> 0] = 0..100` in an operator argument were TRUE. A set or function built from an infinite set is now a value that holds what it is built from, so nothing is lost when it is bound, passed to an operator, substituted for a constant (`S <- Def`) or held in a tuple, record or register. Membership is decided from it, and inclusion and equality are exact for sets of integers. What needs every element of an infinite set is an error that names it, as in TLC, where the bound used to answer: `Cardinality(Nat)` was 101, and `{n \in Nat : n < 5} = 0..4` and `Cardinality({n \in Nat : n < 5})`, right by luck, are errors too. So is a variable or `VIEW` that holds such a set or a function over one, such as `f = [n \in Nat |-> 0]`, as in TLC. `Nat \subseteq Int` stays TRUE, where TLC cannot decide it. A quantifier, `CHOOSE` or assignment over `Nat` or `Int` still uses the bound, with the warning.
- A function set too large to list, such as `[1..20 -> 1..20]`, was built in memory wherever its value was used, until the run was killed. More than 2^24 functions are now held as the two sets, which decide membership, and enumerating them is an error.
- `{s \in SUBSET S : Cardinality(s) >= n}` with a negative `n` was empty, and `Cardinality(s) < n` gave every subset. Both compare as integers now. `{s \in SUBSET S : Cardinality(s) = 0}` is `{{}}` for an infinite `S` too, and so is `kSubset(0, Nat)` of `FiniteSetsExt`.
- `IsFiniteSet`, `Cardinality`, `=` and `\cup` of `SUBSET S` for an `S` of more than 20 elements were an error, because the subsets were listed first (#693). Such a set is now held as `SUBSET S`, and only listing its elements is the error. `IsFiniteSet` of a set that its parts show to be finite, such as `[1..30 -> 1..30]`, is TRUE.
- `5 \in Nat \X Nat` was FALSE, while `5 \in (1..2) \X (1..2)` was an error. Both are errors now, as in TLC, for a value that is not a function. `Seq({})` is `{<<>>}`, which can be enumerated.
- A state variable holding `Nat`, `Int` or `STRING` was read back from a counterexample file as a record. The JSON of a set that is not a list of elements now has `"elements": null`, which a record never has, and `--replay` reads it back as the set.
- The expressions shown for a violated invariant were often `(complex)`, and `~(a = b)` was shown as `~a = b`. Arithmetic, set operators, tuples, `IF` and other common expressions are now written out, with parentheses where they are needed.
- Membership in the `DOMAIN` of a function over a set that cannot be enumerated enumerated it (#655): `{} \in DOMAIN [s \in SUBSET Nat |-> 1]` and `<<>> \in DOMAIN [s \in Seq({1}) |-> 1]` failed, where TLC finds them TRUE. It is now decided as membership in that set.
- `\subset`, `\supset` and `\supseteq` were built in, so a module defining one (`A \subset B == A \subseteq B /\ A # B`) did not parse (#657). They are now user-defined infix operators, as in SANY, with the precedence of the relations. A spec that uses one without defining it is an error, as in TLC, where it used the built-in meaning.
- The columns of a junction list's bullets were ignored inside parentheses, and an operator left of the bullets was applied to the last item instead of the whole list (#455, #456, #459). `( /\ a`, `/\ \/ b`, `\/ c`, `/\ d )` with aligned bullets was a precedence conflict, `( /\ a`, `/\ b`, `=> c )` with `=>` right of the bullets was `(a /\ b) => c`, `/\ a`, `/\ b` and then `= c` left of the bullets was `a /\ (b = c)`, and a `\/ c \/ d` continuing a `\/` list did not parse. Junction lists now follow SANY's grammar everywhere, inside brackets as outside: an item ends at an operator at or left of its bullet, and that operator applies to the whole list. Only `/\`, `\/`, `∧` and `∨` are bullets: a list that starts with `\land` or `\lor`, which tla-rs accepted, is now a parse error, as in SANY, `/\ a`, `/\ b` and then `\land c => d` at the bullets' column is `(a /\ b /\ c) => d`, and the prefix form `\land(a, b)` parses. As in SANY, every token of an item must be right of its bullet, so a `)`, `,`, `THEN`, `ELSE`, `IN`, `CASE` separator, operand or the `!` of a qualified name at or left of the bullet of the item it belongs to, which tla-rs accepted, is now a parse error that names the token.
- A tab before a bullet counted as one column, where SANY advances it to the next multiple of 8, so a list indented with a tab on one line and 8 spaces on the next was read as two expressions (#384).
- `a = ~b = c`, which SANY reads as `a = (~(b = c))`, was a parse error, and a second relation after a quantifier body or a `CASE` arm was applied to the whole expression (`\E z \in S : z = b = c` was `(\E z \in S : z = b) = c`), where SANY reports a precedence conflict. Two relations in a row are now a precedence conflict everywhere, and `~` as the right operand of a relation takes the comparison after it.
- The label of a junction list's first item was dropped, so in `Next == \/ up :: A`, `\/ down :: B` the traces named the action `down` but not `up`. It now names its item as the others do, so a saved scenario with `action: A` for such an item no longer matches and needs `action: up`. A step takes the innermost label reached through `\/` and `\E`: `inc :: A \/ dbl :: B` is `inc :: (A \/ (dbl :: B))`, as in SANY, and its steps are named `inc` and `dbl`. A label inside a conjunct, `LET`, `IF` or `CASE` of a labeled action still gives way to the outer label.
- A bullet with no expression after it (`/\` followed by the next definition, by another bullet at its column, or by a `)`) was reported at the token that follows. The error now says that the item is empty and points at its bullet.
- An expression nested several hundred levels deep, such as 1,000 nested parentheses, overflowed the stack while it was parsed. The parser now grows its stack as evaluation does, also along a chain of prefix operators: 20,000 `~`, `-`, `[]`, `<>`, `ENABLED`, `SUBSET`, `UNION` or `DOMAIN` in a row parse.
- A module written after the root module's closing `====` in the same file, as the tlaplus/Examples model `braf/BufferedRandomAccessFile` writes `RandomAccessFile` and `Common`, was not found: `INSTANCE`, `EXTENDS` and a cfg `PROPERTY` through such a module failed with "instance A not found" or "module Other not found" (#599). Such a module now resolves as in TLC, after a file of its name next to the spec, a search path and a standard module, for the root and for every module it loads. Each module after the root reads as it would from a file of its own: a `====` inside a comment in it does not end it, a module nested in another one belongs to that one, and a line that does not lex (an unterminated string) does not hide the modules after it, and a header written after a comment on its line opens a module as in its own file; between modules, a line opens one only when it is a header written in full, `---- MODULE Name ----`, as SANY's grammar requires, so prose such as `---- MODULE sizes are listed here` does not, and an unterminated `(*` hides the modules after it; a parse error in it is reported at its line in the root's file. TLC's extractor matches lines instead, so it ends such a module at a `====` in a comment and takes a nested module of the same name; with the modules in separate files TLC agrees with tla-rs. A module written only inside a comment is not found: TLA+ does not define modules after the root, and tla-rs chose to ignore module headers and closing lines in comments, where TLC loads them (open discussion in tlaplus/tlaplus#1104). The modules written after the module of another file are not visible, as in TLC.
- A `MODULE` keyword not right after a `----` separator, as in a proof's `BY DEF MODULE A` or `USE DEF MODULE A`, was counted as opening a module, so the module holding it never closed: the modules after it were not found, and a module after a root with such a proof was read into the root, which could check its definitions (an `Inv` or `Init` of the later module) instead of the root's, or reject the text after the root. `MODULE` now opens a module only after a separator, as in SANY (#599).
- A `LET` definition or an operator argument that fails to evaluate, and calls a definition (`LET g == f[x, "Stationary"] IN x = 5 /\ g = 0 /\ x' = x`), stopped the check even where the expression never reaches it, as when the fairness constraints evaluate an action on a step where an earlier conjunct is FALSE (`WF_x(A)`, `SF_x(A)`, `\A p \in S : WF_x(A(p))`, `WF_x(A(f[x, "Stationary"]))`) or an invariant `LET g == f[x, "Stationary"] IN x = 5 => g = 0` is checked (#521). Its error is now raised only where the body reads it, as in TLC; where it is read, the error is the one TLC reports, in the state TLC reports it (with `WF_x(A)` and `A` guarded by `x = 1`, `f[1, "Stationary"]` instead of `f[0, "Stationary"]` where the guard is FALSE). Inside a function constructor or a recursive function definition the deferred error is raised as it is, where it showed as an undefined name, and the inference engine (`TLA_ENGINE=inference`) collects the candidates of a `Next` whose `LET` definition fails with the error deferred, where it stopped on the error or reported "undefined variable `x'`". The TLA+ Examples MultiCarElevator/ElevatorLivenessMedium now passes with TLC's 4122 states, where it failed with `key <<1, "Stationary">> not in function domain` after its state search.
- Without `--symbolic-integers`, membership in `Nat` and `Int` was decided against the sets the search enumerates (`0..100` and `-100..100`), so `1000 \in Nat` was FALSE where TLC finds it TRUE (#600): `Init == x = 1000 /\ x \in Nat` found no initial state, an invariant `x \in Nat` was violated once `x` passed 100, and `-120 \notin Int` held. Membership of a value in `Nat` or `Int` is now decided exactly everywhere (`Init`, `Next`, invariants, properties, `ASSUME`), as in TLC: `\in`, `\notin`, through a definition such as `S == Nat`, `\subseteq Nat`, `SUBSET Nat`, `[a : Nat]`, `[D -> Nat]`, `Seq(Nat)`, `Nat \X Nat`, `Nat \ {0}`, `Nat \cup S`, `Int \ Nat`, `{n \in Nat : P}` (tested without enumerating `Nat`), and the domain of a recursive function `f[n \in Nat]`, so `f[150]` is defined; `"a" \in Nat` fails with TLC's message. Only enumerating `Nat` or `Int` (a quantifier, `CHOOSE`, a set or function built over it, `x' \in Nat` choosing a value) still uses `0..100` and `-100..100`, with the warning of #226, whose warning about a membership test FALSE only because of the bound is gone. The ASSUMEs were already decided this way (`ASSUME N \in Nat` with `N = 1000`, as in the TLA+ Examples CoffeeCan1000Beans).
- `ENABLED` written in an instanced module, and so the fairness of an instance's specification, was evaluated over the variables the `WITH` maps the module's variables to, not over the module's own variables as in TLA+ and TLC (#533). A refinement `PROPERTY A!Spec` with `A == INSTANCE M WITH y <- x % 2` and `WF_vars(Next)` in `M` was rejected ("has a fairness condition or ENABLED over the variables of an instance that maps them to expressions"), and wrong verdicts followed elsewhere: an unnamed `INSTANCE AbsTwo WITH y <- 0, w <- 0` whose `WF` is enabled but never taken passed where TLC reports the property violated, `[]A!NotEn` with `NotEn == ~ENABLED (w' = w + 1)` and `w <- 0` passed where TLC reports the invariant violated, `I!D` with `D == ENABLED (x' = x /\ y' = y + 1)` and `x <- x, y <- x` was violated where TLC passes, and `I!Wrap(x')` with `Help(b) == ENABLED (y' = 0 /\ b = y + 1)` and `y <- x` found 1 state where TLC finds 4. `ENABLED A` in an instanced module now asks whether some next values of the module's variables make `A` true, each variable holding the value of its `WITH` expression: for named, parameterized, unnamed and nested instances, for variables mapped to an expression, a constant, a tuple, record or function, or two of them to one variable, in invariants, actions and properties, and in the `WF`/`SF` of an instance that maps a variable to an expression (tableau engine; the legacy engine rejects such a property). This also holds when the action is that of an instance the module itself declares (`ENABLED J!Next` with `J == INSTANCE N WITH y <- q` in the module): `WF_<<q, r>>(J!ANext)` in a module instanced with `q <- 0, r <- 0` passed where TLC reports the property violated, and `ENABLED J!ANext` was false where TLC finds it true; the same holds when `J` and the `ENABLED` are written in a module the instanced module extends, and for an infix operator the module defines (`ENABLED (q' = 5 /\ r' = 0 ++ 0)` with `n ++ m == q' + n + m`, violated where TLC passes). An instance a `LET` in the module declares is covered by the entry for #641 above. A name bound by an operator parameter, quantifier or `LET` where the action is written, or inside an operator it calls (a `RECURSIVE` one included), is not the module's definition of that name. A user-defined infix operator in the `WF`/`SF` of an instance's specification checked as a `PROPERTY` is resolved to the instance's definition (`WF_<<q, r>>(... /\ 1 ++ 1)` failed with "undefined custom operator"). The legacy liveness engine refuses a cfg `SPECIFICATION` whose `WF`/`SF` comes from an instance that maps a variable to an expression, which it cannot apply, instead of reporting a liveness violation that fairness excludes. An action passed to it as an operator argument keeps the substitutions applied, as in TLC. Errors name an instance and a primed instance operator as written (`I!J!w'`, `Outer!I!MSpec`), not by internal names. The TLA+ Examples MCParReach, EWD840, glowingRaccoon product and TestGraphs now pass with TLC's 393, 302, 305 and 2590 states, and conformance cases LF11, TSREnabledInst and TSREnabledInstExpr now agree with TLC.
- A definition of the infix operator `$` (`a $ b == a - b`), which SANY accepts at precedence 9-13, did not parse. `$` can now be defined and used infix or in prefix form (`$(a, b)`) like `&` and `|`.
- The infix operators between the relations and `^` were parsed on fixed levels that did not follow SANY's precedence ranges, so `1..2 \cup 4..5` did not parse and `0..2*n \cup {nil}` and `1..Len(seq) \ UNION U` read as `0..(2*n \cup {nil})` and `1..(Len(seq) \ UNION U)` and failed with "type mismatch: expected Set, got Int" (#500; tlaplus/Examples LeastCircularSubstring and LoopInvariance/MCQuicksort). Other combinations built a different expression than SANY's without an error: `A \cup B \X C` was `(A \cup B) \X C`, `7 % 2 * 3` was `(7 % 2) * 3`, `B1 (+) B2 (-) B3` was `(B1 (+) B2) (-) B3`, `SUBSET a ^^ b` was `(SUBSET a) ^^ b`, and user-defined backslash operators such as `\prec` (a relation in SANY) and `\star` (with `*`) ranked with `+` (#468). Every operator from `@@` to `^`, built-in or user-defined, now nests by its SANY range, and the bound set of `\A`, `\E`, `CHOOSE` and the set and function constructors takes all of them (`\A x \in 1..2 \cup 4..5 : P`); `1..2..3` is reported as a precedence conflict, as in SANY.
- `\circ`, the standard alias of `\o`, failed with "undefined custom operator: \circ", and a definition of the infix operator `&` or `|` (CommunityModules' `Bitwise` defines `x & y` and `x | y`) did not parse (#523). `\circ` is now `\o` everywhere: on sequences and strings, at its precedence, as an operator parameter, and a definition of either name defines both, as in SANY. `&` and `|` can be defined like the other infix symbols, at the top level, `LOCAL`, in a `LET` and in an extended or instanced module, with SANY's precedence and associativity (`&` 13-13 and `|` 10-11, left-associative; `2 & 3 * 2` and `1 + 2 | 3` are precedence conflicts, as in SANY); without a definition `&` is still the built-in bitwise AND of `Bits`. An infix operator can now be applied in prefix form to two arguments, as SANY allows: `&(a, b)`, `\o(s, t)`, `++(a, b)`, and `-(a, b)` for `a - b` (`-(a)` is still the prefix minus); an argument may bind names, as in `=(\A a, b \in S : P, TRUE)`. Through a named or parameterized instance of a user module, `I!&(a, b)` applies the module's definition, and `I!+(a, b)`, `I!\o(s, t)` or `I!:>(a, b)` the operator of the standard module it extends; `I!=(a, b)` and `I!\in(a, S)` are errors, as in SANY, since `=` and `\in` belong to no module, and so are `Nope!+(a, b)` where `Nope` is not an instance, `I!+(a, b)` where the module of `I` does not import Naturals, and `I!\o(s, t)` where the module has `\o` only from a `LOCAL` definition or a `LOCAL INSTANCE`. `N!+(1, 2)` with `N == INSTANCE Naturals` and `S!\o(s, t)` with `S == INSTANCE Sequences` work too, but the other operators of a named instance of a standard module do not yet (`S!Len(s)` does not parse). An infix operator of an instance can be applied in prefix form, `I!\prec(1, 2)`, `P(0)!\prec(1, 2)` or `I!**(2, 3)`, which did not parse (#476). The TLA+ Examples SchedulingAllocator, AllocatorRefinement and AllocatorImplementation now finish with TLC's 1690, 1690 and 17701 states, SDP_Attack_New_Solution_Spec/MC with TLC's 2881, and SDP_Attack_Spec/MC reports TLC's invariant violation.
- A module without variables, which TLC checks by its ASSUMEs and passes with 0 states, failed with "missing Init definition" when it extended a user module (#520), when its cfg had an `INVARIANT`, `PROPERTY`, `CONSTRAINT`, `ACTION_CONSTRAINT`, `SYMMETRY` or `VIEW`, or a definition was named like an invariant (#580), and with "missing Init definition" or "missing Next definition" when it defined an operator named `Init` or `Next` (#334); with both, or with a cfg `SPECIFICATION`, `INIT` and `NEXT`, it explored 1 state. Such a module is now checked as TLC checks it. Its ASSUMEs are evaluated; then each condition of the cfg that is a constant is evaluated once: an invariant must be TRUE ("the invariant Inv is equal to FALSE", or to the value it has, exit 151, as in TLC), a state-predicate `PROPERTY`, `CONSTRAINT` or `ACTION_CONSTRAINT` that is FALSE is an error naming it, and one that is not a Boolean or fails to evaluate is ignored, for a constraint, or kept, for an invariant or property, as is a temporal `PROPERTY` (`[]P`, `<>P`, `[][A]_v`), which is checked on the states of the run; with no initial predicate left, such a kept condition makes the run fail (exit 151, as TLC's "did not specify the initial state predicate"). A conjunct of the initial predicate of a `SPECIFICATION` written as the name of a definition or a constant, or as `TRUE` or `FALSE`, is evaluated the same way and reported by that name: FALSE is an error ("the spec is trivially false because Init is false"), TRUE is dropped; a conjunct written as an expression (`N > 5`) is evaluated in the initial state, so the run has no state when it is FALSE and the empty state, whose next-state relation is evaluated, when it is TRUE (TLC: 0 and 1 distinct states), and a temporal `PROPERTY` is checked on that state as in any spec. Without such a conjunct the run passes with 0 states, and `--count-satisfying` and the DOT export report on them. A definition named `Init` or `Next` does not define a behavior there, also in the WebAssembly checker, and a cfg `INIT` or `NEXT` and a `VIEW` other than a number or string are cfg errors, as in TLC. The ASSUMEs of the modules a spec extends were never evaluated, in any spec; they now are, before the spec's own, as in TLC, and so are those of a file next to the spec named like a standard module, which TLC loads in its place with the constants it declares. A FALSE or failing ASSUME is reported with its module, line and column, also by the MCP `validate_demo` tool and the presentation and interactive modes. Where a module without variables has both a FALSE ASSUME and a FALSE invariant, tla-rs reports the ASSUME (exit 10) and TLC the invariant (exit 151). The TLA+ Examples CarTalkPuzzle (Model_1 and Model_2), MCReachabilityTestAllGraphs, MCReachabilityTestRandomGraphs and MC_sums_even now pass with TLC's 0 states. `tla --validate` no longer warns that a module without variables extending a user module declares no `VARIABLES`.
- An ASSUME decided membership in `Nat` and `Int` over the bounded sets the search uses (0..100 and -100..100), so `ASSUME N \in Nat` with `N = 500`, `1000 \in Nat`, `-1000 \in Int`, `{500} \subseteq Nat`, `{500} \in SUBSET Nat`, `500 \in Nat \ {0}` or `[a |-> 500] \in [a : Nat]` failed the spec (exit 10) where TLC finds it TRUE. Membership in an ASSUME is now exact, as in the search (#600).
- An `AXIOM`, named or not, was evaluated as an `ASSUME`, so a FALSE one failed the spec (exit 10); TLC does not evaluate AXIOMs. It now only defines its name, when it has one.
- Under `SYMMETRY` a state's representative came from the order in which the symmetric elements first occur in its values, which is not the same for two states that a renaming maps to each other when variables are linked through the elements, so tla-rs kept more distinct states than TLC: a function on the symmetric set together with one of its elements (#525: 12 states where TLC finds 6) and a function from the set to itself (#406: 12 where TLC finds 9). The representative is now chosen by individualization and refinement, as in graph canonical labeling: the elements are colored by a renaming-invariant refinement of the contexts they occur in, a color shared by several elements is split by trying each of them in turn, and the representative is the least image over the renamings reached, so two states are one exactly when a renaming maps one to the other, as in TLC. A function that cycles through all `n` elements of the set costs `n` renamings, not `n!`, and memory stays bounded by the number of elements. Liveness under `SYMMETRY` finds the renaming of each renamed edge from the representative's own renaming instead of searching the group. The TLA+ Examples now find TLC's distinct states: MCFlashWithMutex 2024 (was 2028), MCGermanCMPWithMutex 1107 (1539), MCGermanControl 735 (1017), MCGermanData 852 (1134), SimplifiedFastPaxos Paxos 1207 (9514) and Paxos MCVoting 77 (113). SimplifiedFastPaxos FastPaxos, which ran out of 1 GiB, finds TLC's 25617 states, and conformance case Y1 now agrees with TLC (7894 states, was 11100). Conformance case VR2, whose actions are not symmetric so its count depends on which state of an orbit is the representative, finds 691 states (was 717, TLC 688). Verdicts do not change; the reduced counts can make runs faster.
- A cfg substitution of a constant operator, `CONSTANT F(_)` with `F <- G`, was rejected with "'G' takes parameters, and a constant can only be replaced by a definition without them", so a spec with a constant operator, which only gets a meaning through `<-`, could not be checked (#336). `F` now is the operator `G` wherever it is called, as in TLC: in the root, in the modules it extends, and in instanced modules through an explicit or implicit `WITH`. A definition that takes a different number of arguments than the constant is still an error, now naming both counts ("'G' takes 2 argument(s) and 'F' takes 1"), where TLC reports that the cfg "substitutes for F with G of different number of arguments"; this also replaces the message for a constant without parameters substituted by a definition with them. The TLA+ Examples MCNanoSmall, MCInternalMemory, MCWriteThroughCache, MCLiveInternalMemory and MCLiveWriteThroughCache now finish with TLC's state counts.
- With `TLA_ENGINE=inference`, a variable no conjunct assigns took its current value as its next value, so a primed tuple, record or instance tuple, `<<a, b>>' = <<b, a + 1>>`, `[f |-> a]' = [f |-> 1]`, `<<a, b>>' = <<a, b>>` or `M!vars' = M!vars` (and `UNCHANGED M!vars`, which TLC reads the same way) with `vars == <<y>>` and `M == INSTANCE Q WITH y <- x`, was a test of the current values: a silent run, where TLC and the default engine fail with "undefined variable `a'`" (#257). Such a variable is now unassigned, so reading its primed value fails, as in TLC; one never read keeps its current value, as before. `UNCHANGED <<a, b>>` still assigns `a` and `b`. So that a variable the engine did assign through the fallback is still found: a `LET` whose binding fails (`LET d == 1 \div 0 IN y' = y`) is still searched for candidates, a chain of variables each assigned from the next (`a' = b' /\ b' = c' /\ ...`) is followed to its end instead of three links, and `x' = e` with no candidate for `x` reports the error of `e` first, as TLC does.
- `Op(x')` with `Op(a) == ENABLED (a = 1 /\ x' = 0)` bound `a` to the value of `x'` in the step, so the `ENABLED` held under `TLA_ENGINE=inference` (TLC: 1 distinct state, inference: 2) (#276). An argument or `LET` binding that primes a variable and is read inside `ENABLED` is now substituted, as for a parameter the body primes, so the `x'` of the argument is the one `ENABLED` binds, as in TLC: also through another operator (`Op2(b) == Op(b)`), after the assignment (`ENABLED (x' = 0 /\ a = 0)`, TLC: 4 states, inference: 1), and as the value assigned (`ENABLED (x' = a)` fails on the unassigned `x'`, as in TLC), through an instance operator (`I!En(x')` with `En(a) == ENABLED (a = x + 1 /\ x' = 0)` in the instanced module, TLC: 1 state, inference: 4) and through an operator passed as an argument (`Apply(G, x')` with `Apply(F(_), v) == F(v)` and `G(b) == ENABLED (b = 1 /\ x' = 0)`, TLC: 1 state, inference: 2). A property negating such a call inside `ENABLED`, `[](x < 3 => ENABLED (Act /\ ~I!En(x')))`, was violated under both engines, where TLC passes, also when a recursive operator rotates the argument through its parameters before `ENABLED` reads it (`A(1, x', 1, 2)` with `A(a, b, c, n) == IF n = 0 THEN ENABLED (a = x + 1 /\ x' = 0) ELSE A(c, a, b, n - 1)`, directly or through another operator).
- `--liveness-engine legacy` checked a disjunction of temporal formulas in a `PROPERTY` as the conjunction of its disjuncts, so `[]<>P \/ <>[]Q` was reported violated by a behavior that satisfies `<>[]Q`, where TLC and the default tableau engine find no error (#259). The legacy engine now checks `<>P \/ <>Q` as `<>(P \/ Q)` and `[]<>P \/ []<>Q` as `[]<>(P \/ Q)`, which are equivalent, also under `\A`, and rejects every other disjunction with a temporal disjunct with a config error that names the property and points to the tableau engine. Liveness corpus cases C2 and C118 now agree with TLC under the legacy engine; C14 and C54 are now rejected instead of reported violated.
- A state variable that reaches an instance through operator parameters or `LET` names was bound by value, so the instance primed the value instead of the variable: `Act(w) == P(w)!Step` called as `Act(x)`, `LET c == x IN P(c)!Step`, `P(w)!Q(w)!Step`, an implicit `WITH` (`P(s) == INSTANCE M1`), `N!Go(x)` with `Go(w) == P(w)!Step` in the instanced module, `I!Inc(x)` with `Inc(a) == a' = a + 1` (#613), and chains such as `A(w) == B(w)` with `B(v) == P(v)!Step` or `LET c == w IN LET d == c IN P(d)!Step` explored 1 state with `TLA_ENGINE=inference` where TLC finds 4, and `WF_vars` of such an action was never satisfied, a false liveness violation where TLC passes, under both engines (#266). A parameter or `LET` name now reaches what a step primes when the body primes it, passes it to a parameterized instance, to a parameter of an instance operator or of another operator that reaches it, or binds a `LET` name that reaches it, followed through any number of levels; its argument is substituted, also under `UNCHANGED`, `ENABLED` and fairness, and any other argument is still evaluated once; `UNCHANGED w` with `w` an operator parameter or `LET` name bound to a variable, which failed with "undefined variable" under `TLA_ENGINE=inference` in a spec with an instance, now reads the variable, as in TLC. A primed argument that is not a variable, `Act(x + 0)`, reads `x'` unassigned and fails, as in TLC, where `TLA_ENGINE=inference` explored 1 state: under it, a primed variable no part of the action assigns is now unbound while the action is evaluated, so reading it fails, and a variable never read primed still keeps its value. A chain of primed variables, each assigned from the one before (`b' = a' /\ c' = b' /\ ...`), stopped after four links, so a fifth failed (`e' = d'`) or kept its old value, a false pass where TLC reports the violation; it is now followed to its end.
- A named instance of a module that itself instances another without a name, `I == INSTANCE MO WITH o <- x` with `INSTANCE MN WITH n <- o` in `MO`, failed with "undefined variable `x'`" under `TLA_ENGINE=inference`, where TLC and the default engine check the spec (#267). The definitions the unnamed instance brings in were looked up among the caller's when deciding whether the instance operator primes a variable. They are now read in the instance, through two such levels, a named instance inside, `ENABLED` and fairness.
- An operator passed as an argument to an instance operator, `I!Twice(Inc, 0)` with `Twice(F(_), a) == F(F(a))` in the instanced module and `Inc` the caller's, failed with "undefined variable `Inc`" under both engines, where TLC checks the spec (#252). The arguments of a qualified call were evaluated as values. An argument for an operator parameter is now put in place of the parameter, as for an unqualified call, so it names the caller's operator even when the instanced module defines one of the same name, and the instance's own definitions keep its substitutions. This holds through `P(k)!Op`, `I!J!Op`, `P(k)!J!Op` and a named instance of a module with an unnamed `INSTANCE`, for a `LAMBDA` (one reading a bound name the operator's body binds too included), a caller `LET` operator, an operator parameter passed on (`Apply(G(_)) == I!Twice(G, 0)`), an operator of several parameters, an instance operator (`I!Twice(I!Inc, 0)`, `I!Twice(K!Inc, 0)`), one reading a state variable, and an action the instance applies (`Next == I!Act(Step)` with `Step(a) == v' = a`), in `Init`, `Next`, invariants, `ENABLED` and fairness, also with `TLA_ENGINE=inference`. A value argument, an instance's operator without parameters included (`I!Count(K!Big)`), is still evaluated once. An operator with parameters of a parameterized instance passed as an operator argument, `I!Twice(P(3)!Inc, 0)`, is an error, as SANY rejects it.
- A named instance declared in the module of a parameterized instance was not found: `P(1)!GetJ`, with `P(k) == INSTANCE NKN WITH e <- k` and `J == INSTANCE NKJ WITH d <- e + 1`, `GetJ == J!Get` in `NKN`, failed with "instance J not found" under both engines, where TLC checks the spec (#254). Each such instance is now resolved per `P(args)`, with `P`'s arguments and `WITH` applied to its own `WITH`, as for a static instance: through `P`'s definitions, written directly (`P(1)!J!Get`), deeper (`P(1)!J!K!Get`), with a state-level argument (`P(v)!J!Inc`, priming, `UNCHANGED` and `ENABLED` through both instances) and for a `LET` instance in that module. A parameterized instance declared in an instanced module, `Q(x) == INSTANCE M WITH ...` used as `GetQ(y) == Q(y)!Get`, was not found either, under a static instance (`N!GetQ(2)`, "parameterized instance Q not found"; `N!Q(2)!Get` did not evaluate) and under a parameterized one; it now resolves as `N!Q(2)` and `P(1)!Q(2)`, also through an unnamed `INSTANCE` in the root or a `LET` (#497). A parameter of the inner instance with the name of a parameter of the outer one (`S(x)` around `Q(x)`) is kept apart. A parameter of a parameterized instance named like a constant or variable of the instanced module replaced that name too, ahead of the `WITH`: `P(k) == INSTANCE L WITH z <- 5, k <- 7` gave `P(1)!Get` with `k` 1 instead of 7, a false invariant violation where TLC passes, and through a nested instance (`J == INSTANCE L WITH k <- y` in the module of `P(k)`) `P(10)!J!Inc` found no successor. Such a parameter, and one named like a named instance of the module (`PJ(J)` with `J == INSTANCE ...`), now substitutes only into the `WITH` expressions, and into the implicit substitution of a constant or variable of its name.
- `UNCHANGED vars` in an instanced module, with `vars == <<y, z>>` and the instance substituting `y <- f[1] + f[2], z <- c`, failed with "cannot evaluate `R.vars'`" under the default engine, where TLC checks the spec (#253). A definition whose body is not a tuple of variables was compared whole, `vars' = vars`, which cannot assign `c'`. `UNCHANGED` now splits a definition without parameters whose body is a tuple or a name into its components, as TLC does, also through other definitions, nested tuples, parameterized and nested instances, and so does a tuple a `LET` name or an instance substitution stands for (`UNCHANGED a` with `a <- <<x, f, f[1]>>`), which was compared whole and failed with "undefined variable `x'`": in order, each variable `v` is `v' = v`, which assigns it, and any other component `e` is `e' = e`. A record or function is still compared whole.
- A primed instance operator call, `I!Ident' = I!Ident + 1` with `Ident == r` and `I == INSTANCE M WITH r <- x`, failed with "cannot evaluate `$primed'`: no next-state values are in scope" under the default engine, where TLC assigns `x'` (#268). The primed call was evaluated whole in the next state, which cannot assign a variable. A definition without parameters whose body is a state variable, directly, through a nested instance's operator or through a `LET` body (`LetId == LET a == r IN a`), now stands for that variable when primed, as TLC's `getPrimedVar` follows it, both as an instance operator and as a definition an unnamed `INSTANCE M WITH r <- x` brings in (`Ident' = x + 1`): `I!Ident' = e` and `I!Ident' \in S` assign `x'`, also when the prime comes from an instance substitution (`s <- I!Ident` with `s' = s + 1` in the instanced module) or a parameterized instance argument (`P(I!Ident)!Step`). Each name on the way is resolved where it is read: a `LET` name (nested `LET`s included) to its binding, a name in an instance operator to the instance's definitions (an extended module's included) and a name a substitution brings into it to the root's, and a name a quantifier binds around the prime in the same definition body is never followed to a definition, while one bound in another operator that calls it is: `y' = 2` in `G(z) == y' = 2`, called as `F(1)` under `\E y \in {7}` in `Apply(F(_))`, assigns the variable behind `y == x`, as in TLC. `y' = 2` directly under `\E y \in S` with a definition `y` still fails with "cannot evaluate `y'`", where TLC treats it as a test of the bound value (#588). A primed parameterized instance call, `P(x)!Ident' = e`, still fails, as in TLC. `TLA_ENGINE=inference` found no successor through such a call, a silent single-state run where TLC finds 4; it now takes the primed definition as a candidate source of the variable it stands for, resolved as the default engine resolves it, and finds TLC's states in each form above. Under it, `y' = 2` directly under `\E y \in S` with a definition `y` is still read as the definition primed, where TLC tests the bound value (#588).
- A primed `LET` whose name an instance operator call reads, `(LET z == x IN I!Eq(z))'`, failed with "undefined variable `x'`" under the default engine, where TLC checks the spec (#279). The prime reached the `LET` definition, `z == x'`, and the instance call, which is evaluated whole in the next state, then read `z` there and primed `x` a second time. Such a `LET` is now evaluated whole in the next state, as TLC does, also when the instanced operator holds an `ENABLED`, the `LET` is nested or the name read is a parameter of an operator the `LET` defines. A primed instance substitution, `y'` with `y <- MapSeq(x, LAMBDA m : m + 1)`, failed the same way ("cannot evaluate `F'`: no next-state values are in scope") because the names bound inside it, the recursive function `F` of `MapSeq`'s `LET` among them, were primed as if they were variables; they are now left alone, as when the spec primes the expression itself. A refinement `PROPERTY` through such a mapping, as in the TLA+ Examples EWD998ChanID (`inbox <- Node2Nat(EWD998ChanInbox)`), is now checked instead of failing on the first step.
- Membership in a `UNION` of a single set, `r \in UNION {[0..3 -> Int \union {NULL}]}`, built the whole set on every test, also through an operator call or `LET` whose body is such a `UNION` (#233). The TLA+ Examples Disruptor SPMC, MPMC and MPMC_liveliness, whose `TypeOk` has this form, ran out of memory within seconds; they now finish with TLC's counts. The member is tested for the value without being built, as TLC does; a `UNION` of two or more sets is still built, as TLC builds each member when it sorts them. A filter over a function set, `SUBSET`, `Seq` or a record set, `x \in {f \in [D -> R] : P}`, tests `x \in [D -> R]` and then `P`, as TLC does, instead of building the filter.
- Priming an expression with a `LET` that defines an operator with parameters, `(LET f(a) == a + x IN f(0))' = 1`, failed with "undefined variable `f`" under both engines, where TLC checks the spec (#274). The prime reached the operator's parameter list. Now the operator's body is primed, with its parameters left alone, and a call of it primes its arguments, also when the body reads an outer `LET` name or the operator is `RECURSIVE`. Mutually recursive operators in a primed `LET` still fail (#576). A recursive function defined in a primed `LET`, `(LET f[n \in 0..3] == ... f[n-1] ... IN f[2])'`, failed with "cannot evaluate `f'`" because its own name was primed; it is now left alone.
- An `INSTANCE ... WITH` substitution for an infix constant, `WITH \preceq <- \leq` for `CONSTANT _\preceq_`, did not parse, and neither did the declaration `CONSTANT _\preceq_` (#262). An infix constant is now declared like an infix operator parameter, its uses parse as that operator, and its substitution takes the infix symbol on the left of `<-` and on the right an operator symbol alone, an operator name or a `LAMBDA`, also in a `LET` instance.
- In `Next`, a disjunction or existential reached once every variable was assigned, or one without primes, was evaluated as a boolean that stops at its first true disjunct or witness, so a `TLCSet`, `Print`, `PrintT` or `Assert` in a later disjunct or witness never ran, and one in the rest of the action after it ran once (#345). TLC takes every disjunct and every witness of an action and runs the rest of the action for each, so with `Init == x = 0 /\ TLCSet(1, 0)` and `Inv == TLCGet(1) = 0`, `Next == x < 2 /\ x' = x + 1 /\ (x' > 0 \/ TLCSet(1, 5))` violates `Inv` in TLC and passed in tla-rs. Such a disjunction or existential is now walked branch by branch when one of its branches or the rest of the action can run a side effect, also through `\A`, `IF`, `CASE`, `LET`, `=>`, operator calls and instance operators (but not a root operator passed to an instance operator, #562), and runs each side effect as often and in the same order as TLC. A definition without arguments that reads no state, such as `G == TRUE \/ TLCSet(1, 5)`, is a value TLC computes before the search, so it is not walked (an inline disjunction with the same body as such a definition is not walked either, #561). Otherwise a disjunction or existential is still evaluated as one boolean, which yields the same states with fewer duplicates in the generated count than TLC reports, and skips an error in a later disjunct that TLC reports (#342). `TLA_ENGINE=inference` is unchanged. `Init` is unchanged.
- Invariants were checked after every successor of a state had been generated, so an invariant reading `TLCGet` saw the `TLCSet` of a later successor, and a `TLCSet` in an invariant was not seen by the successors generated after it (#287). `Next == x = 0 /\ x' \in {1, 2} /\ TLCSet(1, x')` with `Inv == x = 0 \/ TLCGet(1) = x` reported `Inv` violated where TLC passes. As in TLC, a spec whose `Next` or invariants use `TLCSet`, `TLCGet`, `Print`, `PrintT`, `RandomElement` or the time now checks each new state's invariants as soon as the state is generated, also outside a `CONSTRAINT` and with a `VIEW` or `SYMMETRY`, and stops generating at the first violation (without `--continue`), so later side effects do not run. Other specs are unchanged. A state outside the `CONSTRAINT` is checked each time it is generated, a `CONSTRAINT` or `VIEW` is evaluated once per successor and its error ends the run, `--continue` reports violations in the order their states are generated, and `TLCGet("queue")` read in `Next` counts the states already checked. With an `ACTION_CONSTRAINT`, invariants are still checked after all successors are generated. With the inference engine (`TLA_ENGINE=inference`), a `Next` that uses none of these is still evaluated without checking each successor as it is generated, so a repeated state outside the `CONSTRAINT` is checked once.
- A cfg substitution scoped to a module, `Name <- [Module] Def` or `Name = [Module] value`, was rejected ("substitution 'Ballot <- [Module] ...' into another module is not supported", or "expected '|->' after record field") (#519). Both now apply as in TLC: the definition of `Name` that `Module` sees is replaced wherever it is used, in `Module`, in the modules extending it and through every `INSTANCE` of it, by `Def`, a definition the spec sees, or by the value, while a definition of the same name in another module, the root included, keeps its own. A built-in operator scoped to a module, a standard one included (`Nat <- [ZSequences] ZSeqNat`, `Cardinality <- [FiniteSets] MyCard`), is replaced everywhere by `<-` and left alone by `=`, as in TLC, and when `Module` instances the module writing the definition with substitutions, only its copy is replaced, `I!Name` included. As in TLC, a scoped substitution replaces the definition only where it is used: a cfg directive naming the definition itself (`INVARIANT Name`, `INIT Name`) checks it as written, and so does `L!Name` through a `LET L == INSTANCE` for a `Name` without arguments (unless it is a number or string literal given a value in the module writing it), while `L!UsesName` and `L!Name(args)` see the replacement. A substitution without a module leaves `L!Name` alone. Conformance case OvrEntryLet now agrees with TLC. A copy held through nested instances is replaced wherever it is reached. `Def` may be a constant the cfg substitutes (`N <- MyN`). Of several scoped directives replacing the same definition (`Num = [B] 1` and `Num = [C] 2` where `B` extends `C`), a `<-` wins over a `=`, then the one scoped to the module TLC processes last, then the last in the cfg; a module reaching a replaced copy and the definition it copies sees the copy's replacement, and a scoped directive beside an unscoped one for the same definition shows through `I!Name` of an instance, as in TLC. A substitution without a module (`Op <- Def`, `Num = 9`) no longer reaches `I!Op` through an instance, named, nested or `LET` (a parameterized one still does), which keeps the written definition as in TLC, while `I!UsesOp` still sees the replacement. A substitution with `<-` naming a module that is not in the spec, or an operator the module does not see, is an error with TLC's wording; one with `=` is then ignored, as in TLC. A substitution without a module now leaves alone a module that sees another definition of the same name, where every module not defining it used the replacement. PaxosHowToWinATuringAward MCPaxosTiny from tlaplus/Examples now agrees with TLC (3,921 states), and Paxos MCPaxos, PaxosHowToWinATuringAward MCPaxosSmall, LeastCircularSubstring Small and Medium and NanoBlockchain MCNanoSmall and MCNanoMedium get past the cfg. Conformance case OvrEntryM now agrees with TLC.
- `tla --validate` said "Validation passed", and MCP `validate_spec` gave no warning, for a spec whose modules SANY cannot parse, when the definition that did not parse was in a module reached only through a named, parameterized or `LET` `INSTANCE` (also one an `EXTENDS`ed module instances), or was a definition of an `EXTENDS`ed module that the root redefines (#300). A module reached only through a named `INSTANCE` that does not parse at all, which model checking already rejects, went unreported too. `--validate` now parses every user module the spec reaches through `EXTENDS` and `INSTANCE`, lists each definition that did not parse and each module that did not parse, and fails; `validate_spec` adds them to its warnings. Each is reported once. Model checking is unchanged: such a definition still fails only where it is used.
- An unbounded quantifier, `\A a, b : P` or `\E x : P`, and the temporal quantifiers `\AA x : F` and `\EE x : F` did not parse, so a module that only states one, in an unused definition, a `THEOREM` or an instanced module's `ASSUME`, could not be loaded (#216): the tlaplus/Examples modules `WellFoundedInduction` and `Nano` (`ASSUME \A data, oldHash, newHash : ...`, instanced by `MCNanoSmall` and `MCNanoMedium`). They now parse and, as in TLC, are an error only when evaluated: "attempted to evaluate the unbounded \A a" in a root `ASSUME` (exit status 10), `Init`, `Next` or an invariant (75). A name bound twice (`\A a, a : P`) is rejected, as in SANY.
- Three constructs SANY accepts did not parse (#522): a `RECURSIVE` declaration after another `LET` definition (`LET One == 1  RECURSIVE G(_)  G(k) == ... IN G(n)`, "expected `IN`, found `RECURSIVE`"), a set map whose bound names several variables (`{<<a, b>> : a, b \in 1..2}`, `{SubSeq(s, i + 1, j) : i, j \in 0..Len(s)}` as in SequencesExt's `SubSeqs`, also mixed with other bounds, `{f(a, b, c) : a, b \in S, c \in T}`), and the subexpression selector `Op!:` (`ASSUME QuorumNonEmpty!:`). Each name of `a, b \in S` ranges over `S`, as in TLC, and `Op!:` is the body of `Op`. As in SANY, a definition is rejected where a name is bound twice by one set map, quantifier or function (`{a : a \in S, a \in T}`, `\A a, a \in S : P`, `[a \in S, a \in T |-> e]`; the duplicate in a tuple binder is now reported as "multiply-defined symbol"), where a tuple binder shares its `\in` with other names (`{e : <<p, q>>, r \in S}`), where a `LET` defines or declares `RECURSIVE` a name twice, declares one `RECURSIVE` that it does not define or defines it with other arguments, and where `!:` follows anything but the name of a definition taking as many arguments as it is given (a variable, a constant, a bound name, a parameter, `(Op)`, `x'`).
- A theorem whose `ASSUME` list holds another `ASSUME ... PROVE`, such as `ASSUME NEW P(_), P(0), ASSUME NEW n \in Nat, P(n) PROVE P(n+1) PROVE \A n \in Nat : P(n)`, failed to parse with "unexpected `BY`", so the TLAPS library modules `NaturalsInduction` and `FiniteSetTheorems`, and every spec that extends them, could not be loaded (#518). Theorems and proofs are now skipped as in TLC, also when an `ASSUME` declares `NEW CONSTANT c`, `NEW VARIABLE v` or `CONSTANT d \in S`, when an `ASSUME` holds a `LET` (`ASSUME NEW c \in Nat, LET a == 1 IN c >= a PROVE ...`), and after `PROPOSITION`, which was not a keyword. A definition right after a proof step label, `<1> P(b) == ...` or on the line after a lone `<1>1.`, became a module definition, checked as an invariant when named like one; it is now local to the proof, as one after `DEFINE` already was. A step named in a `BY`, `USE` or `HIDE` list is not a label, so a module definition after it stays one. A parse error at `NEW` now names `NEW`, where it named `BY`.
- A definition named `Invariant` could not be used: the lexer read `Invariant` as a keyword, so `Inv2 == Invariant`, `THEOREM Spec => []Invariant` or `Holds(Invariant)` failed to parse with "unexpected end of input" or "unexpected `THEOREM`" (#517). `Invariant` is not a TLA+ reserved word and is now an ordinary identifier everywhere: a definition, a use, an operator argument, a record field, a cfg `INVARIANT Invariant`. A definition `Invariant == P` is still detected as an invariant when no cfg lists the invariants, as any name starting with `Inv` is, and is now reported under its name instead of as unnamed. Conformance case TSREnabledInst now gets past the cfg and reports a violation where TLC passes, from #533.

- A cfg `PROPERTY` naming an instance's specification, the usual way to check a refinement (`A == INSTANCE Abstract WITH y <- f(x)`, `Refinement == A!Spec`, `PROPERTY Refinement`), failed with "temporal operator [A]_v (box action) reached eval" (#213): the instance call was taken as a state predicate. An instance operator whose body is temporal is now expanded before classification, with its `WITH` substitutions applied, as TLC does: the instance's initial predicate is checked on the initial states, `[][A!Next]_(A!vars)` on every transition, and its `WF`/`SF` conjuncts are liveness obligations (tableau engine). Parameterized instances (`\A p \in S : A(p)!Spec`) work too. A fairness condition of an instance that maps one of its variables to an expression (`WITH y <- x % 2`) is reported as an error by the liveness check, after the initial and action parts of the property have been checked, since TLA+ evaluates its `ENABLED` over the instance's variables, which tla-rs does not support yet. A qualified name as an action subscript, `[][Next]_M!vars` or `WF_M!vars(Next)`, failed to parse with "unexpected `!`" (#366) and now parses, as in TLC.
- A cfg `SYMMETRY` whose definition reaches `Permutations` through an `IF`, an operator call or a `LET` inside it (`Sym == IF TRUE THEN Permutations(P) ELSE {}`, `Sym == PermsOf(P)`, `Both(S, T) == Permutations(S) \cup Permutations(T)`) was ignored with a warning, so more states were explored than TLC explores (#277). The definition is now followed to its value, as TLC evaluates it, and parts that are not `Permutations` (a `CASE`, a set of functions) are evaluated. A definition whose top operator, as written, has at least as many arguments as its value has permutations, such as `Permutations({a, b}) \cup {[v \in {a, b} |-> v]}`, `IF c THEN Permutations({a, b}) ELSE {}` or `P2({a, b}, {c})` with `P2(S, T) == Permutations(S)`, was applied where TLC applies none, which hid states TLC explores (#411); it is now not applied, with a warning, as in TLC. A definition that only names another (`Sym == Perms`) applies it to no argument and is applied, and a definition the cfg replaces (`Sym <- Other`) is counted as `Other` is written. A part whose evaluation fails, such as an `IF` on a state variable, is now an error, as in TLC, where it was ignored, and so are a definition TLC does not enumerate, such as `{f \in [P -> P] : ...}`, `UNION SUBSET Permutations(P)` or `DOMAIN [f \in [P -> P] |-> 1]` ("The symmetry operator must specify a set of functions" in TLC), a cfg value for the definition (`Sym = {a, b}`), and a definition that is a `LET`, on which TLC fails. The same holds when the function set reaches the definition through a constant the cfg replaces (`P <- FS`), an argument of an instance operator, or a bound name that a later definition shadows (`UNION {P : P \in {[S -> S]}}` with `P == Permutations(S)`). A definition whose value tla-rs cannot tell TLC enumerates, such as the `DOMAIN` of a function it does not see built or a function applied to an argument whose form differs from the members of its domain (TLC binds the one or the other), is not applied, with a warning naming its shape, and so is one reaching an instance operator defined by itself. A permutation that is not part of all the permutations of a set is still not applied, with a warning, where TLC applies the group it generates.
- Operators that SANY cannot mix without parentheses were accepted and read one way, so a spec TLC rejects with a parse error was checked (#299): `7 % 2 + 1`, `x = 0 /\ y' = 1 \/ y' = 2`, a `/\` list continued by `\/` and then `/\` left of its bullet, `UNCHANGED x = FALSE`, `6 * 4 \div 3`, `2 ^ 3 ^ 2`, `p => q => r`, `3 * -2`, `S \cup T \cap U`. Each is now a parse error naming both operators, "precedence conflict between `%` and `+`: parenthesize". As in SANY, two operators conflict when their precedence ranges overlap, unless they are the same left-associative operator; a prefix minus conflicts with an operator before it that binds tighter (`*`, `\div`, `^`); prefix operators conflict the same way with what follows their operand (`DOMAIN f + 1`, `ENABLED x'`). Bulleted `/\` and `\/` lists, parenthesized operands and expressions after a label are not affected. Conformance case E4 now agrees with TLC.
- With `TLA_ENGINE=inference`, `UNCHANGED` of a name that is not a state variable, such as a bound name in `\E p \in S : ... /\ UNCHANGED p`, a tuple holding one (`UNCHANGED <<p, x>>`), or an operator parameter (`Keep(v) == UNCHANGED v` called as `Keep(p)`, also through an `INSTANCE`), failed with "undefined variable `p'`" (#269). It is now `p' = p`, TRUE for a bound name, as on the default engine and in TLC. `UNCHANGED` of a name a `LET` binds to a value, which an operator argument becomes when the operator hands it on (`Apply(Op(_), v) == Op(v)` called as `Apply(Keep, x)`), is still an error, as before, rather than TRUE. Substituting into a parameterized `LET` operator no longer captures a name that is the operator's parameter: `Step(v) == v' = v /\ x' = (LET L(y) == y + v[2] IN L(1))` called as `Step(<<z, y>>)` gave `L(1) = 1 + 1` where TLC gives `1 + y`.
- A built-in or user infix operator written alone as an operator argument, as in `Apply(\cup, {1}, {2})`, `ReduceSet(\intersect, S, T)` or `SortSeq(s, <)`, did not parse (#209). It now stands for the operator applied to its two arguments, as in TLC, for any symbol tla-rs parses between two operands (`+`, `-`, `\cup`, `\intersect`, `\`, `=`, `<`, `\in`, `/\`, `..`, a module's own `\oplus`), and an infix operator parameter may be passed on by its symbol (`Again(_ \ominus _, u) == Apply(\ominus, u, u)`). It parses in the arguments of an operator, of `SortSeq` and of an instance operator, where passing any operator still fails when evaluated (#252).
- An infix operator parameter, such as `\oplus` in `Apply(_ \oplus _, u, v) == u \oplus v`, did not parse: the header was read as four parameters, so `Apply(Plus, 1, 2)` failed with "function Apply expects 4 args, got 3" (#260). A parameter `_ op _` now parses for the infix symbols a module may define (`\oplus`, `\ominus`, `\o`, `\prec` and the other backslash names tla-rs does not build in, `**`, `++`, `:>`, `@@` and the other symbols), in operators defined at the top level, in extended modules and in `RECURSIVE` ones; a use of the symbol in the body calls the argument, an operator name or a `LAMBDA`. A parameter named by a symbol tla-rs builds in (`_ + _` in a module that does not extend `Naturals`) and one of an operator defined in a `LET` (#423) still do not parse.
- `INSTANCE` inside a `LET`, such as `LET G == INSTANCE Graphs IN G!Two`, failed to parse with "unexpected `INSTANCE`" (#210). A `LET` now takes named and parameterized instances (`LET I(x) == INSTANCE M WITH p <- x IN I(1)!Op`), as TLC does. Their `WITH` expressions may use operator parameters, bound variables and earlier `LET` definitions, a `LET` definition named like a constant or variable of the module is substituted for it, and nested instances (`O!J!Op`) resolve. Where an instance of the same name is already in scope, that one applies and a warning names the duplicate, as in TLC.
- Comparing values of kinds TLC cannot compare was FALSE where TLC stops (#284, #191): `1 = {1}`, `"" = <<>>`, `<<>> = {}`, `TRUE = 1`, `[a |-> 1] = <<1>>`, `<<1>> = <<"a">>`, `1 # "a"`, `"a" \in {<<>>}`, `1 \notin {"a"}`, `1 \in STRING`, `"a" \in Nat`, `"ab" \in Seq({"a", "b"})`, and a non-set in `SUBSET S`, a non-function in `[S -> T]`, a non-record in a record set. Each is now an error with TLC's message, such as "Attempted to check equality of integer 1 with non-integer: {1}", in invariants, `Init`, `Next`, recursive functions and the default engine's constraints on assigned variables. A model value still compares unequal with anything, a sequence equals a function on `1..n`, a record a function on strings, and values of different sizes are unequal before their members are compared, as in TLC. A scenario step tested against a successor of another kind does not match, and under `TLA_ENGINE=inference`, which tests every candidate value of a variable against the whole predicate, any comparison or membership test of values of different kinds in `Init` or `Next` is FALSE, so `Init == x = 0 /\ x # "a"` and `Init == x = 0 /\ ~("a" \in Nat)` pass under it where TLC errors; an error from evaluating an operand, such as `F["a"]` in `3 \in F["a"]`, and invariants still raise the error. TLC compares the parts of two sets, functions or records, and the fields of a record or values of a function tested against a record or function set, in an order tla-rs does not know (it orders strings by their first use in the run), stopping at the first part that differs. So the error is raised only when no order could find the values unequal first: two sets of the same size only when every member of one's difference cannot be compared with any member of the other's, two functions on the same domain only when every pair of differing values cannot be compared, `x \in S` only when `x` cannot be compared with any member, and a record or function tested against `[a : S]`, `[D -> R]`, `S \X T`, `SUBSET S` or `Seq(S)` only when no part is outside its set. Sets of different sizes, functions on different domains (unless the domains themselves cannot be compared, as in `[i \in {1} |-> 0] = [a |-> 0]`) and records with different fields are unequal. Where TLC's order meets an incomparable pair first, such a comparison is FALSE where TLC errors (SYNTAX_STATUS lists these differences).
- A membership test in a symbolic `\cup`, `\cap` or `\` stopped at the first operand that decided it and never evaluated the other one, so an error there was missed, as in `<<1>> \in Seq({1}) \cup F["a"]` with `"a"` outside `F`'s domain. Both operands are now evaluated, as TLC does.
- With `TLA_ENGINE=inference`, an evaluation error in `Init` or `Next` was dropped where TLC and the default engine report it: `Init == x = 1 \div 0` failed with "no initial states found" (#236), and an error in one branch of an `\E`, such as `x' = 7 % (1 - n)` for `n = 1` after a guard conjunct, lost that branch and the check passed (#297). The engine now reports an error raised by the value of `x = e` or `x' = e` that reads no variable the engine has not assigned yet, where TLC evaluates it: through conjuncts that hold, the `IF`/`CASE` branch and, in `Next`, the `=>` consequent their guards select, every disjunct and every witness of an `\E`. An expression behind a false guard, or one that reads a variable not yet assigned, still only gives no candidate. Inference goes through `Init` and `Next` once, as before, so a `TLCSet`, `Print` or `PrintT` runs no more often: the error is kept while inference goes on, and the guards above it are evaluated once more only then, never when they use `TLCSet`, `Print`, `PrintT`, `TLCGet`, `RandomElement` or the time; a guard's own error is then reported too. A definition that failed to parse, used in `Init`, is now reported as on the default engine instead of "no initial states found".
- `UNCHANGED` of an expression other than a name, a call of a user operator, an index or a selector did not parse (#367): `UNCHANGED Len(q)` and `UNCHANGED Cardinality(S)` failed with "unexpected `Len` (expected identifier)", `UNCHANGED (a + 2*(b + c))` with "unexpected `+` (expected `)`)", which made the glowingRaccoon `clean` model fail where TLC passes with 63 states, and `UNCHANGED <<x, f[i]>>` with "expected identifier" (#357: `UNCHANGED <<f[1], x>>` now passes with TLC's 2 states). `UNCHANGED e` now takes any operand SANY accepts, a built-in operator call, a parenthesized expression followed by an index or selector (`UNCHANGED (f)[1]`, `UNCHANGED <<y, f>>[1]`), a tuple of expressions, `DOMAIN f`, `{x}`, `IF ... THEN ... ELSE ...`, and is `e' = e`, as in TLC; each component of a tuple is unchanged separately, so a name in it still assigns its variable, and so does an operand that is a variable once its `LET` definitions are unfolded, as `UNCHANGED (LET z == y IN z)`. An operand that leaves a variable unassigned, as `UNCHANGED (x + y)` alone in `Next`, is an error, as in TLC, on the default engine; `TLA_ENGINE=inference` keeps the variables' values and passes, as it does for any variable an action leaves unassigned. A primed operand is rejected as SANY rejects it, in any form: `UNCHANGED (x' + 1)`, `UNCHANGED Op(x')`, `UNCHANGED f[x']`, and a definition of the module that primes, named in a tuple (`UNCHANGED <<x, Q>>` with `Q == y' + 1`); a definition from an extended or instanced module is not checked.
- A debug build rechecked every successor by evaluating `Next` again, which ran a `TLCSet` or `Print` in `Next` once more and could fail the recheck on a valid spec (conformance case IR2, #451). The recheck is now skipped when evaluating `Next` again could be observed.
- With `TLA_ENGINE=inference`, an `Init` that reaches a variable only through `\E`, an operator call, a `RECURSIVE` operator, `IF`/`CASE`, `LET`, or a definition the cfg substitutes for `Init` (`Init <- MCInit`) found no initial states, or silently dropped some of them (#289, #256, #239). The engine's initial-state candidates now look through each of these, as its next-state candidates already did. A call is followed only when its body can assign the variable (`x = e`, `x \in S`). A recursive operator that can, but whose conditions read a variable the engine has not assigned yet, is an error past 4096 nested calls, or 256 with arguments that cannot be evaluated yet ("recursive `R` does not settle while variables it reads are not yet assigned"), where its candidates would be cut short; so is a recursive call with an argument that cannot be evaluated yet and is not a name (`R(n - 1, a + a)` called as `R(3, x)`, which TLC also rejects), since substituting it grows at each call. Neither error stops a conjunction that assigns the variable in another conjunct (`x \in 0..3 /\ R(x, x)`).
- An infix operator defined in a `LET`, such as `LET a \succ b == a > b IN 2 \succ 1`, failed to parse (#261). A `LET` now takes infix definitions named by a backslash word (`\succ`, `\oplus`, `\o`) or a symbol (`**`, `:>`, `@@`), as TLC does. Uses in later definitions of the `LET` and in its body apply it, also where the symbol is built in or defined at the top level, which SANY rejects as a multiple definition.
- `TLCSet(i, v)` with a negative index `i` was accepted, and `TLCGet(i)` read the value back (#286). It is now an error, as in TLC: "The first argument of TLCSet should be a nonnegative integer, but instead it is: -1". `ENABLED <<A>>_v`, and the `WF`/`SF` fairness built on it, now stops at the first step of `A` that changes `v`, as TLC does. So a branch of `A` after it is no longer evaluated. With `TLA_ENGINE=inference`, `ENABLED A` is now computed by the same walk as on the default engine, which follows TLC's order. Before, it tried candidate steps in value order, so a step TLC never reaches could fail first.
- A user-defined infix operator named by a symbol, such as `a ** b == a * b` or `a (/) b == a \div b`, failed the whole module with "unexpected `*`" (#186). The symbols SANY lets a module define (`!!`, `##`, `$$`, `%%`, `&&`, `**`, `++`, `--`, `...`, `//`, `::=`, `:=`, `<:`, `=|`, `??`, `^^`, `|-`, `|=`, `||`, `-|`, and `(.)`, `(/)`, `(\X)` for `\odot`, `\oslash`, `\otimes`) now parse, as definitions and in expressions with SANY's precedence, and a module may define `:>` and `@@` itself. A module that brings in one defining `:>`, `@@`, `\oplus`, `\ominus` or `\o`, by `EXTENDS` or an `INSTANCE` without a name, uses that definition, where it used the built-in operator; a `LOCAL` definition or `LOCAL INSTANCE` is not passed on to the modules extending it. An infix operator a module reaches through a `LOCAL INSTANCE` (`\prec`, `:>`) was undefined when another module extended it, and now applies. A module's own `\oplus`, `\ominus`, `\odot`, `\oslash` and `\otimes` now bind as SANY ranks them too: `a \oplus b \ominus c` is `a \oplus (b \ominus c)`, where it was `(a \oplus b) \ominus c`. Evaluating one the module does not define is an error, so `x--1` is no longer read as `x - (-1)`; SANY rejects it when parsing.
- A prefix minus applied only to the first operand of a product-level operator, where SANY ranks it below them: `-7 \div 2` was `-4` and `-2 ^ 2` was `4`, where TLC gives `-3` and `-4`. It now applies to the whole product, as in SANY, also for `**`, `//`, `&&`, `\odot` and the other operators at that level.
- `a % b` with `b <= 0` gave a value where TLC stops (#189). It is now TLC's error, "The second argument of % should be a positive number, but instead it is: b"; `\div` keeps accepting a negative divisor, as in TLC.
- `TLCGet(i)` for an index `TLCSet` never set gave FALSE where TLC stops (#193). It is now an error. Each check, `--sweep` run and scenario or demo replay starts with no `TLCSet` values, before its ASSUMEs are evaluated, so one run no longer reads a value an earlier run stored.
- `ASSUME Name == e` and `THEOREM Name == e` (also `LEMMA`, `COROLLARY`) did not define `Name`, so a later use failed with `undefined variable` (#214, #234). Both now define it, as in SANY; as in TLC, a cfg directive cannot name it. A definition or theorem body that fails to parse inside parentheses no longer turns off junction-list alignment for the rest of the module.
- An operator passed to a higher-order operator (`KeepN(LAMBDA n : n < 3, S, 1)` calling `T(e)`) was not seen when analyzing the callee, so a constant quantifier domain built with it was rejected as state-dependent, and a doubly recursive such operator under `SPECIFICATION` hung (#391). The callee is now analyzed with its operator arguments substituted.
- `SelectSeq` and `SortSeq` took only a `LAMBDA` as their operator argument (#212). They now take an operator name, an operator parameter, a `LET` operator or an instance operator too, as TLC does. `SortSeq` sorts as TLC does (an insertion sort), and a comparator that fails, or is not an order, no longer gives a wrong result or a panic. A test or comparator with the wrong arity is an error even on an empty sequence.
- A module without its closing `====` line was accepted, so a truncated file was checked as if it were whole (#282). It is now an error, "the module is not closed: expected a ==== line before the end of the file", as SANY rejects it. A `====` after other text on its line ends the module, as in SANY (#341), and the rest of a module header line is read as module text.
- An operator argument or a zero-parameter `LET` definition that fails to evaluate (`7 \div 0`) stopped the check even where it is never used (#296). It is now evaluated only where it is used, as in TLC: an argument that fails is deferred and its error raised only if the body reads it. A failing argument that reads a primed variable is substituted as before. A cfg `SYMMETRY` that passes a state variable to an operator ignoring it (`F(p) == {a, b}`, `Permutations(F(x))`) is now applied, as TLC, where it was ignored with a warning.
- A cfg `ACTION_CONSTRAINT` was ignored with a warning, so transitions TLC does not take were explored (#232). It is now evaluated on every transition, after the `CONSTRAINT`, with the successor bound to the primed variables; a successor whose transition falsifies it is handled as one outside the `CONSTRAINT`, as in TLC: checked against invariants and action properties, not explored, not a deadlock, and counted only for `WF`/`SF` enabledness. An error in it names the `ACTION_CONSTRAINT` and shows the successor. Scenario, replay and interactive modes do not apply it and warn.
- Once every variable is assigned, the default engine evaluates the rest of an action as a boolean, as TLC does, instead of walking both sides of a `\/` and every witness of an `\E`: a side effect in a disjunct TLC never reaches, such as `TLCSet(1, 5)` in `x = 0 \/ TLCSet(1, 5)`, no longer runs and no longer gives a false invariant violation (#345). Transition labels are kept. `TLCSet` with an index that is not an integer gives TLC's message.
- `<<A>>_v` used as an action, in `Next` or an action it calls, was an error, "temporal operator <<A>>_v (diamond action) reached eval" (#188). It is now the action `A /\ v' # v`, as in TLC, in both engines and under `ENABLED`. A disjunct `<<A>>_v` of `Next` is labelled with the name of `A`, as `[A]_v` is, in traces, per-action counts and scenario `action:` steps.
- With `TLA_ENGINE=inference`, `WF`/`SF` of an action that is not a disjunct of `Next`, and `ENABLED <<A>>_v`, failed with ``undefined variable`` (#298). Both engines now compute the steps of `ENABLED <<A>>_v` with the default engine's walker, so an `A` that leaves a variable of `v` unassigned is an error under both, as in TLC.
- `ENABLED <<A>>_v` whose subscript is an operator parameter or a `LET` name (`EnW(v) == ENABLED <<A>>_v`) was always FALSE: the subscript was primed as the value bound to the name instead of the expression it stands for.
- A cfg `SYMMETRY` that TLC rejects was checked without symmetry after a warning (#270). It is now an error when a part of its union reads a state variable (`{x}`, `Permutations({x})`), is a set written out with a literal that no permutation can be (`{1}`, `{<<a, b>>, <<b, a>>}`), or when the definition is an empty set. Elements that are not literals (`{-1}`, `{c}`) still only warn (#460).
- A line-leading `/\` or `\/` at or left of a junction list's bullet, but right of any enclosing bullet, was a parse error where SANY continues the expression with it as an infix operator applied to the whole list (#301). This covers a list in an `IF` branch followed by `/\` (``unexpected `/\` (expected `ELSE`)``), a nested `/\` list in a junction-list item, a `/\` at the column of a `\/` list's bullet, and a `\/` left of a `\/` list's bullet. An `ELSE` branch list followed by `/\` left of its bullet took the `/\` outside the `IF`, a wrong result; it now extends the branch, as in SANY. A continuation that mixes `/\` and `\/` without parentheses is a precedence-conflict error, as in SANY.
- A state's invariants are checked when the state is generated, as in TLC, instead of when it is taken off the queue (#265). A state outside the `CONSTRAINT` is checked every time a step reaches it: an invariant that reads `TLCGet("level")` is evaluated at every level the state is reached at, where a violation was missed, and under `--continue` each step into it counts, as in TLC `-continue`. When several checks fail, the one TLC reports is reported: on a successor the `CONSTRAINT` is evaluated first, then the invariants, then the action properties and the refinement step; on an initial state the invariants come before the initial-state predicates of a `PROPERTY` and the refinement's `Init`. `TLCGet("distinct")`, `TLCGet("level")` and `TLCGet("queue")` in an invariant read the values as they stand when its state is generated, as in TLC. `TLCGet("generated")` counts the initial states too, `TLCGet("diameter")` grows only with states within the `CONSTRAINT`, a `CONSTRAINT` and an action property read the stats as they stand when their state is generated (`generated` counting it, the current queue, `level` of the state constrained), whether or not the spec has invariants, and an initial-state predicate of a `PROPERTY` reads `TLCGet("level") = 1`, as in TLC. A violation in a state generated just past `--max-states` or `--max-depth` is reported, where the limit was reported before, and a violation reports the depth of the deepest state kept so far, as TLC does: the violating state's when it is new, not when it is outside the `CONSTRAINT` or already seen. Under `--continue`, a state that violates several invariants counts once, for the first, as in TLC `-continue`.
- `--check-refinement` checks a step into a state outside the `CONSTRAINT`, where a violation TLC reports was missed.
- An equality under `=>` in `Init` or `Next` did not assign its variable, so `(x = 1 => y = "a")` left `y` unassigned and the check stopped with "undefined variable" (#290). `A => B` is now evaluated as TLC does: `A` is evaluated, and when it holds `B` is explored with its assignments, otherwise the conjunct holds. `TLA_ENGINE=inference` still finds no initial states for such an `Init`.
- With `TLA_ENGINE=inference`, `TLCSet`, `RandomElement`, `Print` and `PrintT` in `Init` or `Next` ran in an order and a number of times TLC does not (#288, #487). The engine collects the values each variable can take, skipping conjuncts such as `TLCSet(1, 3)`, then checks every combination of them against the whole predicate. So `Init == TLCSet(1, 3) /\ x = TLCGet(1)` found no initial states, `x \in 1..TLCGet(1)` failed with "cannot enumerate the values of `x`", a `Next` that assigns from `TLCGet` after a `TLCSet` of a primed value (`x' = x + 1 /\ TLCSet(6, x') /\ y' = TLCGet(6)`) lost the step and reported a false deadlock, `x = RandomElement(S)` drew one value while collecting and another while checking and lost the state, a `TLCSet` counter in `Init` or in a guard of `Next` counted once per candidate combination or twice per state (a false invariant violation), `TLCGet` of an index never set after a `TLCSet` in `Init` reported "no initial states found" where TLC reports the error, and a `Print` printed twice. The engine now evaluates `Init`, and each `Next` relation, with those built-ins silenced and the `TLCSet` values and random seed put back afterwards. When that evaluation reached `TLCSet`, `RandomElement`, `Print` or `PrintT`, or read a `TLCSet` value of a predicate that calls `TLCSet`, its result is dropped and the predicate is evaluated by the default engine's walker, which follows TLC's order, as on the default engine. `TLCGet` of a statistic (`"level"`, `"distinct"`, ...) does not cause it.

## [0.24.13] - 2026-12-09

### Changed

- `Cargo.lock` is now tracked (#425), so `cargo build --locked` works in a clean checkout and a build of a given revision resolves the same dependency versions. It was listed in `.gitignore`, and `--locked` failed with "cannot create the lock file".

### Fixed

- A label was accepted only after a junction bullet, or after `/\` and `\/` in a quantifier body or `IF` branch. It is now accepted wherever an expression may start, as in SANY: inside parentheses, `(lbl :: e)` (#422), in `CASE` arms, the parts of `IF` and `LET`, function and operator arguments, and set, tuple and record elements; at the start of a definition body (#420); and on the right operand of an infix operator, `a /\ lbl :: b` (#312). The label covers the rest of the expression it starts.
- A label on a temporal formula is read through, as in TLC: on a fairness conjunct of the `SPECIFICATION`, `(fair :: WF_vars(Next))`, and on a `PROPERTY` such as `l :: <>P` or `[](l :: <>P)`. A label over `[][Next]_v`, or over an action property `[][A]_v`, is not read through, as TLC does not, and the formula is refused.
- A label with parameters, `lbl(i) :: e`, which SANY requires under a bound variable, did not parse (#308).
- A label on a branch of a disjunction under `\E`, `\E i \in S : (a(i) :: A) \/ (b(i) :: B)`, did not name the branch's steps: they were reported as unnamed.
- With `TLA_ENGINE=inference`, an `Init` with a labelled conjunct found no initial states.

## [0.24.12] - 2026-12-09

### Changed

- An unbounded `CHOOSE x : P` is now an error, "attempted to evaluate the unbounded CHOOSE", as in TLC (#190). `CHOOSE v : v \notin S` used to give a fresh model value and `CHOOSE v : v = e` gave `e`. The usual idiom works the TLC way: a cfg `CONSTANT NoVal = NoVal` for a definition `NoVal == CHOOSE v : v \notin S` replaces the definition with the model value, so the `CHOOSE` is never evaluated. A cfg `Name = value` for a definition that is not a declared constant is now an operator override, as in TLC, where it had no effect before; `-c Name=value` and the MCP and wasm constants do the same and win over the cfg. A value for the definition named by `VIEW` is rejected, and `--sweep` of a definition is an error instead of being ignored. `test_cases/official/Paxos.cfg` gets `CONSTANT None = None`, the line TLC needs for that spec.
- `Cardinality` and `IsFiniteSet` are an error when the spec does not import `FiniteSets` through `EXTENDS`, a module it extends or an unnamed `INSTANCE` (#192): "Unknown operator `Cardinality`: it is defined in the standard module FiniteSets, which the spec does not extend", as SANY reports. `EXTENDS TLC`, `Bags` or `Sequences` does not export them. The check also runs in `--validate` and MCP `validate_spec`.
- `Permutations(S)` is the set of functions from `S` onto `S`, as in TLC, instead of a set of sequences (#263), so `p[a]` applies a permutation to a model value. A permutation of `1..n` is still the sequence it equals. A cfg `SYMMETRY` is read from the definition, so symmetry reduction is unchanged. `Permutations` of 10 model values, the size cap, takes about twice the time and memory it did.
- A cfg `SYMMETRY Sym` is read as TLC reads it (#247): `Sym` may be `Permutations(S)` or a union of them, through other definitions too, with each `S` evaluated once the modules are loaded. Before, only a literal `Permutations(C)` of a set constant was applied and any other form was ignored with a warning. Two sets with an element in common are one symmetric set. A part of the union that is not a `Permutations` is ignored with a warning, as in TLC.
- `tla --validate` fails, with exit 1, on a module holding a definition that did not parse, and lists each one with its file, line and column (#185). It reported "Validation passed" before. MCP `validate_spec` now also warns about such a definition in an `EXTENDS`ed module.
- A block comment still open at the end of the file is a lexer error, "unterminated comment", as SANY reports it; the rest of the file was silently skipped before. Prose after a `----` separator on its line is read as module text and is an error, as in SANY, where it was silently dropped.
- An evaluation error in a `CONSTRAINT`, `VIEW`, refinement mapping or action `PROPERTY` evaluated on a successor names that check instead of `Next`, and the trace ends at the successor (#271). `--json` reports it as `constraint_error`, `view_error`, `refinement_error` or `property_error`, where it was `next_error`.
- With `continue_on_violation`, MCP `check_spec` returns `invariant_violation` with the first recorded trace, or `property_violation`, where it returned `ok` (#196), as the CLI's `--continue --json` does.
- `--scenario` and MCP `replay_scenario` prepare the spec as a check does before replaying (#294): the `ASSUME`s are evaluated, so a false one stops the replay and a `TLCSet` in one has run, an unassigned constant is reported as missing, and `INSTANCE`, cfg `<-` substitutions and `BOOLEAN` work in a replay.

### Fixed

Parser and lexer:

- `UNCHANGED (y)` and `UNCHANGED (<<x, y>>)` did not parse, and `Spec == Init /\ []([Next]_vars)` was refused as a `SPECIFICATION` (#250). The operand of `UNCHANGED` may now be in parentheses, and a parenthesised `[A]_v` under `[]` is read as `[][A]_v`.
- `UNCHANGED f[i]` and `UNCHANGED r.a` failed with "undefined variable `f'`" (#255), and `UNCHANGED M!vars`, `UNCHANGED P(1)!vars` and `UNCHANGED Op(a)` did not parse (#211). Each is now `e' = e`, as in TLC. A tuple holding such an operand, `UNCHANGED <<f[1], x>>`, still does not parse (#357).
- `(ENABLED A)'` was read by priming `A` (#249). It is now `ENABLED A` evaluated in the next state, as in TLC.
- Text before the line that opens the module, such as a source link or prose, made the spec fail to parse (#204). The lexer now starts at the first line of at least four dashes followed by `MODULE`, as SANY does. An indented `---- MODULE` header and an indented `====` are accepted.
- Block comments nest, as in SANY (#203): `(* outer (* inner *) still comment *)` is one comment. A `====` inside the outer comment could end the module early before.
- A `----` separator is recognised anywhere between tokens, and the rest of its line is read (#350, #351). Before, `---- Next == x' = x` lost `Next`, and an indented separator was read as four minus signs. `====` ends a module anywhere between tokens.
- The remaining Unicode operator forms are lexed as their ASCII spellings (#194): `≜`, `⇔`, `÷`, `⟨ ⟩`, `↝`, `←`, `∘`, `‥` and the user-definable infix operators (`≺`, `⊗`, `⊔`, `≈` and the rest). Junction-list columns are counted in UTF-16 code units, as SANY counts them, so bullets aligned after `≜` or under `∨ ∧` parse, and `⟨Next⟩_vars` takes its subscript.
- A `LET` in an item of an `IF` branch's junction list ran past the next bullet (#206): `THEN /\ s' = LET k == 1 IN e` followed by `/\ n' = n + 1` was read with the second bullet inside the `LET` body. Items of such a list are now whole expressions that end at the next bullet, which also fixes an infix `/\`, `=>` or `<=>` inside an item, a line-leading `\/` continuing an item, and a label on a later item.
- A quantifier body or `IF` branch ended at an operator on a later line left of its first token even with no enclosing junction list, leaving the bound variable out of scope in the rest (#229, #201). It now ends only at the bullet of an enclosing junction list, as in SANY. An `IF` condition written as a `/\` list is a junction list.
- A line-leading `\/` after an operand, outside any junction list, ended the disjunction unless it sat in the column of the first `\/` (#183), so `IF n = 1 \/ n = 2` followed by `\/ n = 3 THEN` failed. It now continues the disjunction.

Instances and cfg:

- In `I == INSTANCE M WITH c <- Foo`, where the instancing module and `M` both define `Foo`, `c` read `M`'s `Foo` when the parser had not inlined the caller's: a definition from `EXTENDS`, a `RECURSIVE` operator or a function definition (#245, #242). An argument of an instance's operator, `I!Set(Foo)`, had the same fault. In the same path: `UNCHANGED y` with `y` substituted by an expression is `e' = e`, a `WITH` substitution is no longer captured by an instanced operator's parameters, an instanced module's infix operator no longer collides with an identifier of the same name, and a parameterized instance's arguments that read state are substituted as expressions, so `P(s)!Step` steps `s`.
- A cfg operator override whose right side is a declared constant, `CONSTANT Base <- N`, failed with "no definition 'N'" (#281). `Base` now takes `N`'s value, as in TLC, for a definition of the root or of a module it extends, and for a built-in. A `VIEW`, `INIT` or `NEXT` replaced by a constant is rejected with TLC's message.
- A constant module (no `VARIABLE`, `Init` or `Next`) failed with "missing Init definition" (#215). It is now checked by its `ASSUME`s and reports no error with 0 states when they hold, as in TLC, when it has no invariant, `PROPERTY`, constraint, `SYMMETRY` or `VIEW` and extends no user module.
- `--check-refinement A` did not check `A!Init` on an initial state outside the cfg `CONSTRAINT` (#273), so a spec whose excluded initial state breaks the abstract `Init` passed. It is now a refinement violation, as in TLC.

Output and reporting:

- `--json` printed the human header before the JSON object, so stdout was not valid JSON (#291). The header, and the `Config:` line of `-v`, are left out under `--json`.
- `--trace-json` wrote `"action": null` for every step (#198). Each step now carries its action, a refinement violation's trace is written, and an evaluation error's trace names its steps in `--trace-json`, `--json` and the CLI.
- Under `--continue` and `continue_on_violation`, the violation counts were dropped when the search ended at a deadlock or at a state, depth or time limit (#280). Every `--json` `stats` object now carries `violation_count`, `violations_by_invariant` and `violations_by_property`, the text messages list them, MCP `violations` is filled, and `--quick` exits with failure when violations were found.
- A parse warning gave its location as a byte offset, `at offset 95..98` (#217). It now reads `--> file:line:column`, counted in characters. A definition that runs into the end of input and the warnings for dropped temporal parts of a `*Spec` now have a location, in MCP output too.
- MCP `validate_spec`, `list_invariants` and `check_spec` dropped the parse warnings when applying the cfg failed (#303). They are returned with the error.
- A definition used as a cfg `CONSTRAINT` or `VIEW` was listed among the predicates "that may have been intended as invariants" (#200), and with a cfg `INVARIANT` list the warning advised an `Inv` prefix, which does not make the definition checked (#197); it now says to list it under `INVARIANT`. A non-boolean invariant reported "expected Bool, got Bool" (#195) and now reports the value's type.
- The `value was:` note of a type mismatch printed the whole value, 129 KB for a set of 20,000 elements (#292). It is cut at 200 characters, followed by the value's size.

## [0.24.11] - 2026-10-24

### Fixed

- Inside an instance, a constant or bound variable of the caller with the name of one of the instanced module's operators was read instead of that operator wherever the operator was reached through a name the parser does not inline, such as a constant of a module it instances that the operator substitutes implicitly (#244): with `CONSTANT C = 5` in the root, `I == INSTANCE M`, `C == 9` in `M` and `INSTANCE Leaf` in `M` reading `C`, `I!Read` was 5 where TLC gives 9, in invariants, actions and properties alike, and through a parameterized `P(k) == INSTANCE M` too. Each instance's operators are now referred to by keys of its own.
- A definition imported by an unnamed `INSTANCE`, used in the `WITH` of a named instance of a module that imports a definition of the same name, read the instanced module's definition: with `INSTANCE M WITH C <- 1` and `I == INSTANCE X WITH D <- Val`, where `X` has `INSTANCE M WITH C <- 2`, `I!D` was 2 where TLC gives 1. Each unnamed copy of a module now has keys of its own, and the `WITH` expression refers to the copy the spec imports.
- A named `J == INSTANCE N` declared in a module the spec instances was not found (#240): a definition of that module using `J!Op`, reached through `I == INSTANCE M` or an unnamed `INSTANCE M`, failed with "instance J not found". As in TLC, each instance of `M` now has its own `J`, an unnamed one included, whose `WITH` expressions take `M`'s substitutions (`z <- y` in `M` with `y <- x` gives `z <- x`) and which inherits those of the names `M` declares for the names it substitutes implicitly. A nested `WITH` expression that uses an operator of `M` calls `M`'s operator even when `N` defines one of the same name, and the root can reach the nested instance as `I!J!Op`, at any depth (`I!J!K!Op`), as can the module itself (`J!K!Op`). A substitution of a constant the module gets through `EXTENDS` reaches its nested instances too, and a nested instance's constant left to the implicit substitution reads `M`'s operator of that name when `M` defines one. A module that instances itself is reported as a cyclic dependency. A parameterized `P(k) == INSTANCE N` inside an instanced module, or any nested instance under a parameterized `P(k) == INSTANCE M`, is still not found.

## [0.24.10] - 2026-10-21

### Fixed

- A top-level function definition `f[x \in S] == e` did not parse (#187), so a use of it failed with its parse error. It is now a definition, recursive or not, as inside a `LET`, and `f[x \in S, y \in T] == e` is accepted in both places. A function definition is not taken for `Init`, `Next` or an invariant by its name, and an instanced module's function is applied through the instance (`I!fact[4]`, `P(2)!f[3]`).
- A function constructor with several bound variables, `[a \in S, b \in T |-> e]` or `[a, b \in S |-> e]`, did not parse (#207). As in TLC, it is a function on `S \X T`, and its bound variables may be tuples (`<<b, c>> \in T`).
- Applying a function to several arguments, `f[a, b]`, did not parse (#208), nor did `[f EXCEPT ![a, b] = e]`. It is `f[<<a, b>>]`, as in TLC. This is how Echo from tlaplus/Examples writes `anc[n, initiator]`; MCEcho now gives TLC's 75 states.
- `(A \X B) \X C` was the set of triples `A \X B \X C` instead of pairs whose first element is a pair, so `<<<<1, 2>>, 3>> \in (A \X B) \X C` was FALSE where TLC finds it TRUE. A parenthesized product is now one component of the product around it.
- `f[n \in Nat] == IF n = 0 THEN 1 ELSE n * f[n - 1]`, in a `LET` or at the top level, failed with "integer overflow in multiplication": the function was built over all of `Nat`'s bound before `f[4]` was read. Applying a function definition, or a constructor `[x \in S |-> e]`, now evaluates it only at the points the application reaches, each once, and checks the argument against the domain by membership, as TLC does, so a value the application does not need is not computed. The applications of a `LET` function share the values computed so far, a primed application such as `(fact[x])'` is evaluated the same way in the next state, and a top-level function definition passed to an operator (`Op(fact)` with `Op(f) == f[4]`) is applied rather than built. An addition in a recursive function's body that overflows is reported as "integer overflow in addition", as elsewhere; it wrapped around in a release build and panicked in a debug build.
- A recursive `LET` function in an action, `x' = f[x]` with `LET f[n \in S] == ... f[n - 1] ...`, failed with "undefined variable `f`" while computing successors, and the inference engine (`TLA_ENGINE=inference`) silently found no successors for it; TLC checks it.

## [0.24.9] - 2026-10-21

### Fixed

- A named `I == INSTANCE M` gave only the definitions written in `M` (#237): a definition `M` gets through `EXTENDS` or an unnamed `INSTANCE` failed as `I!Foo` with "operator Foo not found in instance I", and a definition of `M` that used one failed with "undefined variable". As in TLC, an instance of `M` now has every definition of `M`, with its `WITH` substitutions reaching the variables and constants `M` extends.
- `--check-refinement A` passed a spec that does not refine `A` when the abstract module's variables are declared in a module it extends: they were missing from the refinement mapping, so a concrete step that is no abstract step went unreported. They are now mapped like the abstract module's own variables, and the step is a refinement violation, as in TLC.
- A named `INSTANCE` declared in a module the spec extends was not found (#231): `Inv == I!Ok` in the extended module, or a use of `I!Ok` in the root, failed with "instance I not found". It is now resolved as if declared in the spec, unless the spec declares its own `I`. This is how MCParReach from tlaplus/Examples uses `R == INSTANCE Reachable` from ParReach; its `PROPERTY Refines` still runs into #213.

## [0.24.8] - 2026-10-19

### Changed

- A release publishes the WebAssembly package `tla-checker` to npm again, through npm trusted publishing (OIDC) from the release workflow, so no npm token is stored in the repository; npm generates provenance for it. The package's version now follows the crate's (npm had 0.9.0) and includes the TypeScript declarations. Its README is `WASM.md`, which now covers installing it from npm. A prerelease version is published under the `next` dist-tag.

## [0.24.7] - 2026-10-11

### Fixed

- A cfg `Op <- Def` whose `Op` is a defined operator, not a declared constant, was rejected (#219): `Init <- MCInit` in MCtcp, and `Seq <- LimitedSeq` in MCBinarySearch, MCMajority, MCParReach and MCReachable from tlaplus/Examples. As in TLC, the definition of `Op` the root module sees is replaced wherever it is used: in the root, in the modules it extends or instances, and as `Op` itself, so `INIT Init` and `SPECIFICATION Spec` use the replacement, fairness included. A module that defines an `Op` of its own keeps it, and a bound variable or parameter named `Op` is left alone. `Def` may take parameters, operator parameters included, and must take as many as `Op`.
- A cfg substitution of a built-in operator was silently ignored, or rejected for `Seq` (#202): `Nat <- NatOverride` in MCBakery, MCLamportMutex and MC_sums_even, where the default bound applied instead. `Nat`, `Int` and the operators of the standard modules (`Seq`, `Cardinality`, `Len`, `Append`, the `Bags` and `TLC` operators, …) can now be replaced, and `Def` may itself be `Nat`, `Int`, `BOOLEAN` or `STRING` (`Nat <- Int`). A substitution whose name is neither a declared constant, a definition, nor such a built-in was also ignored; it is now an error, as in TLC.

## [0.24.6] - 2026-10-10

### Fixed

- Priming an expression primed every name in it, so a bound variable or an operator parameter inside it failed with "undefined variable `p'`" (#223): `w[p]'` in an action `Bump(p)` called under `\E p`, as in Huang, MCEWD687a and MCYoYoNoPruning from tlaplus/Examples. As in TLC, only state variables are primed: a quantifier-bound variable or a constant keeps its value, and priming an operator parameter primes the argument expression, so `After(a) == a'` called as `After(x)` gives `x'`. This holds for calls the parser inlines, for operators of extended and instanced modules, for infix operators and for a `LET` name primed in its body.

## [0.24.5] - 2026-10-10

### Fixed

- An unnamed `INSTANCE M` (`LOCAL` or not) did not bring M's definitions into the module that declares it: a use failed with "undefined variable", and a cfg could not name them (#218, #205). As in TLC, M's definitions are imported with its `WITH` substitutions applied, whether the `INSTANCE` is in the root module or in a module it extends, transitively; this is how the CommunityModules use one another, so `SeqOf` and `MapThenFoldSet` from `SequencesExt` are now defined. Each instantiation keeps M's scope: a definition of the instancing module does not replace one M calls, and a `LOCAL INSTANCE` in an extended module is seen only by that module. A standard module that M extends or instances is loaded, so M may use `Nat` when the root does not extend `Naturals`. A module that cannot be found is skipped with a warning, wherever the `INSTANCE` is.

## [0.24.4] - 2026-10-09

### Changed

- The documentation was checked against 0.24.3 and corrected throughout. Notably:
  - `SYNTAX_STATUS.md` has a "Known Differences from TLC" table, with an issue for each one (#186–#194) in place of the "100%" coverage table.
  - `CLI_GUIDE.md` lists every option.
  - `MCP.md` covers every `check_spec` input and output.
  - The examples and the practical guide run as written, and their figures were re-measured.
  - `ARCHITECTURE.md`, linked from the README but never published, is published and describes the current source.
- The project is licensed under MIT OR Apache-2.0, as `Cargo.toml` already declared; `LICENSE-MIT` and `LICENSE-APACHE` are added, and the README no longer says MIT only.
- `tla --help` lists the `action: <Name>` and `action: <Name>; <expr>` scenario lines, and the `tla-mcp` instructions name `max_seconds` among the budgets behind `limit_reached`.
- `cargo make wasm` no longer needs npm; the unused npm packaging and publishing tasks are removed (npm releases stopped at 0.9.0).

## [0.24.3] - 2026-10-09

### Fixed

- `Len`, `\o`, `SubSeq` and `Tail` failed on a string with "type mismatch: expected Tuple, got Str" (#175). As in TLC, they treat a string as a sequence: `Len("abc") = 3`, `"ab" \o "c" = "abc"`, `SubSeq("abcd", 2, 3) = "bc"`, `Tail("abc") = "bc"`. Its elements are UTF-16 code units, as in TLC, so `Len("😀") = 2`; a slice that splits such a character holds U+FFFD for the half it keeps, where TLC holds a lone surrogate. A string concatenated with a sequence, in either order (`"ab" \o <<"c">>`), is an error, as in TLC; `Head`, `Append` and `"abc"[1]` still reject a string, as TLC does.
- `SubSeq(s, m, n)` with `m > n` is the empty sequence whatever `m` and `n` are, as in TLC; `SubSeq(<<1, 2, 3>>, 9, 2)` failed with "SubSeq index out of bounds". An index outside the sequence's domain is now reported with the index and the domain.

## [0.24.2] - 2026-10-08

### Fixed

- A recursive function whose recursive call is an operand of an operator other than `+`, `=` or `\` (`IF n = 0 THEN 1 ELSE n * f[n - 1]`) never finished: each such call computed the whole function again, from scratch (#181). It now reuses the values computed so far. The same held for a recursive function that uses an operator defining its own function of the same name, which also read the outer function's values. A recursive call outside the function's domain (`f[n \in 1..3] == n * f[n - 1]`) is an error, "key 0 not in function domain", as in TLC, instead of a value added to the function.

## [0.24.1] - 2026-10-07

### Fixed

- A backslash followed by a name was read as one operator, so `S\used` lost the identifier and failed to parse (#178), and a predefined operator was matched by its shortest prefix, so `\intersect` was read as `\in` before `tersect` and `\exists` as `\E` before `xists`. A backslash now takes the longest predefined operator name, as in SANY, and before any other name it is set difference. `\equiv` is equivalence.
- An operator called inside a function constructor `[j \in S |-> ...]` saw its caller's value for a parameter both name the same (`SeqToSet(seq)` called from `Refs(seq)`), a silent wrong value (#179). The argument is now bound to the callee's parameter, as elsewhere, and is still evaluated only where it is used. In the same place, a `LET` value was read through any variable the `LET` body binds with the same name (`LET j2 == j + 1 IN \E j \in S : j2 = j + 1`), and a `LET` operator with parameters (`LET g(y) == y + 1 IN g(j)`) failed with "expects 0 args"; both now behave as outside a function constructor.

## [0.24.0] - 2026-10-06

### Fixed

- A definition that did not parse was dropped with a warning, so each use of it failed with "undefined variable", often with a "did you mean" suggestion for another name, far from the real cause (#171). It now stays defined, with a body that fails with its parse error: a definition tla-rs cannot parse (`\EE`, a function definition `f[x \in S] == ...`) does not stop a spec that never uses it, and a use of it reports that it is defined, with the line, column and parse error, instead of an undefined name. That holds wherever the name is used: in evaluation (an operator, an infix operator, a definition of an instantiated module used through `Instance!Op` or by another of its definitions), as `Init`/`Next`, as an invariant detected by its name (`Inv*`, `TypeOK*`, `NotSolved*`), which fails the check instead of going unchecked, and in a cfg `INIT`, `NEXT`, `INVARIANT`, `PROPERTY`, `SPECIFICATION`, `CONSTRAINT`, `VIEW`, `SYMMETRY` or `Name <- Def`; `--count-satisfying` skips it with the parse error. A definition from a module loaded through `EXTENDS` or `INSTANCE` names the module's file. A broken `*Spec` definition, which used to be dropped without a warning, now gets one, and a body that ends before the next definition starts (`Op == x $$ 1`) is reported as a failure of that definition instead of a top-level error. A failed `M == INSTANCE ...` makes `M!Op` report its parse error instead of stopping the parse. A `THEOREM` or `LEMMA` name is no longer read as an operator definition, so `THEOREM InvT == ...` is not taken for an invariant, and an `ASSUME ... PROVE` inside a proof is skipped with it, as is a definition in a proof's `DEFINE` step or in a `LET` of a theorem or proof step, so `<1> DEFINE InvX == ...` is not taken for an invariant either.
- Text after the module's closing `====` was parsed, so a note after the end of a module (as in `CarTalkPuzzle.tla`) was a parse error. It is ignored, as in SANY.
- A module loaded through `EXTENDS` or `INSTANCE` that does not parse is reported with its file, line and column, before the cfg is applied, and as a parse error in MCP. Through `INSTANCE` it used to be a warning followed by "instance not found"; a module that cannot be read or that extends itself is now an error there too, as through `EXTENDS`.
- A duplicate name in a tuple binder (`\E <<a, a>> \in S : ...`) is reported at the binder.

### Changed

- Library API: `Expr` has an `Unparsed` variant holding an `ast::UnparsedDefinition`, `Spec::unparsed_definition` returns why a definition did not parse, `modules::merge_extended_declarations` returns an error for a module that does not parse, and `PrepareSpecError` has a `ModuleParse` variant.

## [0.23.3] - 2026-10-06

### Fixed

- A string literal ended at an escaped quote, so `"a\"b"` failed to parse, and a trace value holding nested JSON (`"[\"4916d32b\",\"work-1\"]"`) failed with an error pointing inside the string (#172). As in SANY, `\"`, `\\`, `\n`, `\t`, `\r` and `\f` now stand for one character each, any other escape is an error, a string the line or the input ends inside is an error at its opening quote (it used to swallow the rest of the module), and values, record keys included, are printed with their escapes, as TLC prints them. A cfg string keeps its backslashes, as in TLC.
- `STRING`, the set of all strings, was an undefined variable (#173). It is now a built-in infinite set: `s \in STRING` holds for every string, and enumerating it (`\A s \in STRING : ...`) fails with "cannot enumerate the infinite set STRING", as TLC rejects it. An infinite set reached through an operator (`StrOf(n) == STRING`) is decided by membership too, in `\in`, `\subseteq` and in the domains of `[S -> T]`, `SUBSET` and `Seq`, as is `Nat`/`Int` under symbolic integers.

## [0.23.2] - 2026-10-06

### Fixed

- An operator passed as an argument to another operator failed with "undefined variable": `Apply(F(_), v) == F(v)` called as `Apply(Lt, x)`, a `LAMBDA` argument, a `LET`-defined operator, and `Gen(A(_), k) == ENABLED A(k)` called as `Gen(Step, 2)` in a property (#135). The argument was bound as a value; it is now substituted into the operator's body, where a call of the parameter becomes a call of the operator (or the `LAMBDA` applied to the call's arguments). This covers `LAMBDA`s, operators named by a parameter or a `LET`, operators of an `INSTANCE` (`Apply(I!Lt, x)`), calls the parser inlines, calls of operators of extended modules, an operator passed on through another operator's parameter, operators with several parameters, and actions built this way in `Next`, under both engines.
- An inlined call let a parameter capture a call-site name used in another argument: `Pair(a, b) == <<a, b>>` called as `\E b \in {7} : Pair(b, 1)` gave `<<1, 1>>` rather than `<<7, 1>>`, a wrong verdict with no error. The parameter is now renamed when another argument mentions its name.

## [0.23.1] - 2026-10-06

### Fixed

- A junction list followed by `=>` or `<=>` at or left of its bullet column took the operator into its last item, so `/\ x > 10 /\ x < 20` over two lines followed by `=> x = 42` meant `x > 10 /\ (x < 20 => x = 42)` and a guarded invariant was reported violated (or held) for the wrong reason, with no error (#167). As in SANY, a token at or left of the innermost bullet column now ends the list's current item, so the list is one operand of the expression it starts: `(x > 10 /\ x < 20) => x = 42`. This holds for `/\` and `\/` lists, nested lists (the innermost bullet decides), and an item ending in a quantifier, `IF` or `LET`; an `=>` right of the bullet still continues the item.
- `=>` and `<=>` bound tighter than `/\` and `\/` after a junction operand: `TRUE \/ TRUE => FALSE` meant `TRUE \/ (TRUE => FALSE)`, and `/\ FALSE => TRUE /\ FALSE` meant `(FALSE => TRUE) /\ FALSE`, each giving the wrong verdict silently. `=>` now binds looser than `<=>` and `~>`, which bind looser than the junctions, as in TLA+: a list item is a whole expression ending at its bullet, so `/\ A` followed by `/\ P ~> Q` is `A /\ (P ~> Q)`, no longer `(A /\ P) ~> Q`.

## [0.23.0] - 2026-10-05

### Fixed

- A `PROPERTY` `[]P` whose `P` holds an action in a `LET` definition or an operator argument, such as `[](LET a == Inc IN ENABLED a)` or `[]En(Inc)`, was classified as an invariant, where TLC treats it as a temporal property: the violation was the same, but it was reported as an invariant violation (#134). Properties are now classified by expression levels computed as SANY and TLC do (`level::LevelAnalysis`): under the tableau engine, `[]P` is an invariant only when TLC's level bound of `P`, which counts a `LET`'s definitions and an application's arguments, is that of a state (`ENABLED` makes its operand a state formula, so `[](ENABLED Inc)` stays an invariant). The legacy engine keeps classifying such a `[]P` as an invariant.
- `[]P` over an action not under `ENABLED`, such as `[](x' >= x)` or `[](UNCHANGED y)`, was taken as an invariant and failed while checking with "undefined variable"; it is now rejected when the cfg is applied, as SANY rejects it ("[] followed by an action not of the form [A]_v").

### Added

- `level::Level`, `level::Levels` and `level::LevelAnalysis`.

## [0.22.1] - 2026-10-05

### Fixed

- With the inference engine (`TLA_ENGINE=inference`), actions built from operators the parser does not inline lost successors (#164): an action of an extended module referenced by name (`DStep /\ UNCHANGED <<b, c, r>>`) produced none, so the spec deadlocked in its initial state, and an operator called with primed arguments (`IsTwice(y', x')`), from an extended module or through a `LET`, produced no candidates for them. Candidate inference now follows a definition without parameters referenced by name, and substitutes primed arguments and `LET` bindings into the body rather than evaluating them. An operator is substituted into once per expansion, so a `RECURSIVE` operator called with a primed argument does not expand without end. An error while inferring candidates through an `INSTANCE` operator is now reported instead of being ignored.
- With the inference engine, a primed variable whose candidates depend on another primed variable (`x' \in {1, 2} /\ y' = 2 * x'`) was refined against the first candidate of the other only, so `y' = 4` was never generated and an invariant violation was missed. Refinement now infers candidates under every combination of the current candidates (up to 256 combinations; beyond that, the first candidates as before).

## [0.22.0] - 2026-10-05

### Added

- cfg `VIEW Name` (#156): as in TLC, states with the same value of the zero-parameter definition `Name` are one state of the search, the first one reached standing for all of them, so auxiliary or history variables can be kept out of the state space. A step merged into a state it did not reach is still evaluated on the state it reached when checking liveness, so fairness and step formulas such as `[]<><<A>>_v` see the actual step. Under `SYMMETRY` the view is the least over every renaming of the state, as in TLC, so states whose views differ only by a renaming are one state (beyond 720 renamings the view of the representative state is taken instead, with a warning); liveness under both `SYMMETRY` and `VIEW` is checked on representative states, with a warning.
- `checker::CheckerConfig::view`.

### Fixed

- `VIEW`, `ALIAS` and `POSTCONDITION` were not cfg directive keywords, so after a list directive such as `INVARIANT` the keyword was read as one more name of the list and the error blamed a missing definition called `VIEW` (#156). They are now directives, ending the list before them; `ALIAS` and `POSTCONDITION` are reported as not yet supported and ignored.

## [0.21.3] - 2026-10-04

### Fixed

- `UNCHANGED tvars` with `tvars == <<vars, l>>` and `vars` itself a defined tuple of variables did not leave the variables inside `vars` unchanged, and failed with "variable(s) not assigned" (#153). A definition without parameters under `UNCHANGED`, including the `UNCHANGED v` that `[A]_v` stands for as an action, is now expanded through nested tuples and definitions to the variables it names, so the trace-validation idiom `UNCHANGED <<vars, l>>` works.

## [0.21.2] - 2026-10-04

### Fixed

- A second `VARIABLE`/`VARIABLES` declaration replaced the first instead of adding to it, so the variables declared earlier were undefined ("undefined variable" while evaluating `Init`) (#152). Every declaration now adds its names. As in SANY, declaring a name again with the same kind (`VARIABLES x` then `VARIABLE x`, or `CONSTANTS N, N`) is a warning and the name is declared once, and a name declared both as a `CONSTANT` and as a `VARIABLE` is a parse error.

## [0.21.1] - 2026-10-04

### Fixed

- A cfg could not name a definition from a module the spec EXTENDS: `INIT`, `NEXT`, `SPECIFICATION`, `INVARIANT`, `PROPERTY`, `CONSTRAINT` and `SYMMETRY` each failed with "definition '...' not found in spec" (#151). The definitions of every user module reached through `EXTENDS` are now part of the spec when the cfg is applied, a module's own definition taking precedence over one it extends, so a spec split across modules, such as a trace validation spec extending its base specification, can be driven by a cfg.

## [0.21.0] - 2026-10-04

### Fixed

- `VARIABLES` declared in a module the spec EXTENDS were not state variables of the spec, so a definition from that module that reads one failed with "undefined variable" and `--validate` reported "no VARIABLES declared" (#159). Trace validation specs, which EXTEND the base specification, could not be checked at all. The variables and `CONSTANTS` of every user module reached through `EXTENDS` are now declared in the spec, ahead of its own, as in TLC; a constant declared only in an extended module must now be given a value like any other.

### Added

- `modules::merge_extended_declarations`, which the CLI, the library loader (`load::prepare_from_path`) and the MCP server call after parsing.

## [0.20.0] - 2026-10-04

### Added

- cfg constant substitution `Name <- Definition` in a `CONSTANT`/`CONSTANTS` section, as in TLC (#154): the constant takes the value of the zero-parameter `Definition`, evaluated once the modules the spec extends and instantiates are loaded, so it may use their operators and the other constants, substituted ones included in any order. A value given for the same name by `--constant`, `--sweep` or the WASM API overrides it. A missing definition, one with parameters, one that does not evaluate to a constant value (it reads a variable, say), a substitution for a defined operator rather than a constant, and the module-scoped form `Name <- [Module] Definition` are each reported with a message instead of failing to parse at `<`.

### Changed

- `ast::Spec` has a `constant_substitutions` field, and `checker::PrepareSpecError` a `ConstantSubstitution` variant (`config_error` in `--json`, phase `config` in MCP).

## [0.19.1] - 2026-10-04

### Fixed

- A `\/` that begins a line right of the bullet of the junction list it sits in, continuing the item's expression, was rejected as a misaligned bullet ("unexpected `\/`") and the definition holding it was dropped (#155): in `\/ \E o \in Ops : A(o) \/ B(o)` followed by a line `\/ C(o)` indented past the bullet, the third disjunct is part of the quantifier's body. As in SANY, a quantifier body, an `IF` branch or a list item now ends only at a junction at or left of the innermost enclosing bullet, and a `\/` right of its own list's bullet continues the current item. Under a `/\` bullet, such a continued `\/` was also attached outside the quantifier, so its bound variable was undefined; it is now inside.

## [0.19.0] - 2026-10-04

### Fixed

- The enabledness of a `SPECIFICATION`'s `WF_v(A)`/`SF_v(A)` was read only from the steps of the state graph, so fairness over an action the next-state relation never takes (`Spec == Init /\ [][Next]_x /\ WF_x(Jump)` with `Jump` not part of `Next`) was never enabled, and a stuttering cycle where TLC finds `A` enabled was accepted as fair, reporting a violation TLC does not (#133, corpus C186, both engines). When no step of the graph shows `<<A>>_v` enabled in a state, it is now decided from the action itself, as `ENABLED <<A>>_v`. The fallback is skipped when `A` is syntactically a disjunct of `Next` (or an instance `B[x := c]` of a disjunct `\E x \in S : B` over a constant set `S`), where the graph's steps already decide it, so specifications whose fairness is over parts of `Next` check as fast as before.

### Changed

- `liveness::FairnessTable::build` takes a `liveness::FairnessContext` (excluded successors, variables, constants, definitions and the next-state relation) in place of its separate arguments.

## [0.18.1] - 2026-10-04

### Fixed

- `[A]_v` outside `[][A]_v`, such as `ENABLED [A]_v` or a property `[][[A]_v]_w`, failed to parse ("unexpected `_`") and the definition holding it was dropped (#136). It now parses as the action `A \/ UNCHANGED v` (`A \/ v' = v` for a subscript that is not a variable or a tuple of them), so `ENABLED [A]_v` is TRUE, as in TLC.

## [0.18.0] - 2026-10-03

### Fixed

- Liveness under `SYMMETRY` was checked on the representative states the search keeps, so a property stated per element of a symmetric set (`\A p \in P : pc[p] = "wait" ~> pc[p] = "cs"`) could be reported violated by a cycle that follows a different element on each lap, and a counterexample was a sequence of representatives that need not be a behavior (#140). Liveness is now checked on the graph expanded by the symmetry group: every renaming of every reachable representative, with each step renamed alongside its source, so a reported cycle is a behavior of the specification and the verdict is the one TLC gives without `SYMMETRY`. The state search itself stays reduced. When the expanded graph would exceed `--max-states`, liveness falls back to the representative states with a warning. On 195 specifications with `SYMMETRY`, the tableau engine now gives TLC's verdict without `SYMMETRY` on all of them; TLC with `SYMMETRY` disagreed on four.

### Added

- `symmetry::SymmetryConfig::group` (every renaming of the symmetric sets, up to a limit), `SymmetryConfig::permute` and `symmetry::Permutation`.

## [0.17.2] - 2026-10-03

### Fixed

- A built-in operator application with parenthesized arguments (`Len`, `Head`, `Tail`, `Append`, `Cardinality`, `SubSeq`, the `TLC` and `Bags` operators and the like) ended the expression, so a prime, function application or record access after it failed to parse: `Len(s)'`, `Head(s)[1]` and `Head(r).a` were rejected with "unexpected `'`" (or `[`, `.`), and the definition holding them was dropped (#146). They now parse, and evaluate as in TLC.

## [0.17.1] - 2026-10-03

### Fixed

- Priming a call the parser does not inline, such as one to a `RECURSIVE` operator, primed only its arguments, so the operator's body read the current state: `[][x' = 2 => ~Below(1)']_v` reported a violation TLC does not (#144). The whole call is now evaluated in the next state, as a guard or a value in the next-state relation too. Priming an `INSTANCE`'s operator (`I!Op(args)'`) primed the instance's name and failed to evaluate; it is now evaluated in the next state as well.

## [0.17.0] - 2026-10-03

### Added

- Priming a defined operator (`Inv'`) in an expression whose definitions the parser has not expanded, such as a scenario step, evaluates the operator in the next state, as TLA+ specifies: every state variable it reads, directly or through the operators it calls, takes its next-state value, while bound variables and constants keep their meaning. Priming an operator where no next state is in scope, or that reads a state variable with no next-state value yet, is an error naming the operator, rather than a silent reading of the current state.
- `ENABLED` in the next-state relation is evaluated while states are generated, as in TLC; it was rejected before.
- `scenario::build_definitions` is public, so an embedder can build the definition table once and reuse it with `execute_scenario_with`.
- `scenario::execute_scenario_stuttering` replays a scenario that records only some of the system's steps: between two recorded steps the spec may take up to `max_stutter` transitions of its own, found by breadth-first search. A trace collected from a running program needs this, because instrumentation never sees every step the spec models. `ScenarioResult::stutters` reports how many unobserved transitions the replay took, and a failure says the budget it searched within. `execute_scenario` and `execute_scenario_with` are unchanged: they allow no stuttering.

### Changed

- A scenario is replayed from each initial state in turn until one admits it, instead of always using the first state `Init` produces. `ScenarioResult` reports `init_index` and `init_count`, and a failure that exhausted several initial states says how many were tried.

### Fixed

- `Next == \E p \in Procs : A(p) \/ B(p)` attributed every transition to `Next`, so `transitions_by_action`, counterexample action labels and MCP `check_spec` stats could not tell the branches apart; writing the same relation as a top-level disjunction was the only way to keep the labels. The quantifier is now distributed over the disjunction (`\E x \in S : A \/ B` is `(\E x \in S : A) \/ (\E x \in S : B)`), so each branch keeps its own label under both engines.

## [0.16.0] - 2026-10-02

### Changed

- The tableau liveness engine is now the default (#120). It checks any temporal `PROPERTY` the way TLC does, including nested temporal operators, disjunctions, `ENABLED`, and `WF`/`SF` as obligations, and enforces the `SPECIFICATION`'s temporal conjuncts as assumptions. `PROPERTY` conjuncts are classified on their syntax, as in TLC, so a conjunct such as `~<>P` is now checked as a liveness property rather than rewritten into an invariant. Properties the previous engine rejected are now checked; properties both engines accept get the same verdict on the liveness oracle's TLC-confirmed corpus, except where the previous engine disagreed with TLC. `--liveness-engine legacy` (MCP `liveness_engine: "legacy"`) selects the previous engine.

## [0.15.1] - 2026-10-02

### Fixed

- A cfg `SPECIFICATION` with more than one `[][Next]_v` conjunct was checked with the first as its next-state relation, and the others were silently ignored (#130). It is now rejected, as in TLC, and conjuncts reached through definitions (`Spec == Init /\ BoxNext`) are counted too.

## [0.15.0] - 2026-10-02

### Fixed

- Under `SYMMETRY`, liveness checking judged fairness and `<<A>>_v` / `[][A]_v` steps on the representative of the state a step reaches, which can rename the elements of the symmetric set, so `WF_vars(Enter(p1))` looked disabled where `Enter(p1)` was enabled and a liveness violation that does not exist was reported (#129). Steps are now judged on the state they actually reach, with either engine. Library API: `graph::Edge` has a `renamed` field holding that state when symmetry renamed it.

## [0.14.0] - 2026-10-02

### Fixed

- An evaluation error while checking liveness, after the state search, was reported as an invariant error (`invariant_error`, MCP `phase: "invariant"`, "error occurred while evaluating invariant"). It is now its own result (#137): `liveness_error` in `--json` output, with the property it occurred in and the search statistics; MCP `phase: "liveness"`, with the property named in the message and `partial_stats` set; and in the CLI, a note naming the property, or the fairness constraints when the error is in them. Library API: `CheckResult::LivenessError`.

## [0.13.0] - 2026-10-02

### Added

- The tableau liveness engine (`--liveness-engine tableau`) checks `ENABLED` and `WF`/`SF` inside a temporal property (#120). A `WF_v(A)` in a `PROPERTY` is an obligation, checked as `[]<>~ENABLED <<A>>_v \/ []<><<A>>_v` (`SF_v(A)` as `<>[]~ENABLED <<A>>_v \/ []<><<A>>_v`), so a property can be a whole abstract specification such as `AInit /\ [][ANext]_v /\ WF_v(A)`. The `SPECIFICATION`'s temporal assumptions may use `ENABLED` too.
- The legacy engine also evaluates `ENABLED` in the state predicates of the properties it checks (`[]<>~ENABLED A`).
- The liveness oracle has 65 new TLC-confirmed cases; under the tableau engine it agrees with TLC on 193 of its 198 cases. 1500 random properties using `ENABLED`, `WF` and `SF`, and 1833 cases written by an adversarial reviewer, gave no false passes or false alarms against TLC.

### Changed

- `ENABLED A` holds in a state when `A` has a successor from it, computed from `A` itself, whether or not `Next` takes it; `ENABLED <<A>>_v` holds when one of those successors changes `v`. As in TLC, `A` may leave unassigned a variable that `v` does not depend on; leaving one that `v` depends on is an error.
- `ENABLED` is evaluated wherever it appears in an invariant, a `PROPERTY` or a liveness check: under `<=>`, `CASE`, set comprehensions, `Cardinality`, function constructors and the like, and with the action given through a `LET` definition or as an operator argument. Library API: `eval::EvalContext` now holds only `state_vars`, since `ENABLED` reads the current state and the constants from the evaluation environment.
- With the legacy engine, a `PROPERTY` it cannot check is rejected with a message that points to `--liveness-engine tableau`.
- Under the tableau engine, `--validate` and MCP `validate_spec` report a property the engine cannot check (one using `TLCGet`, say), the error `check_spec` would give before the state search.
- The `tla-mcp` server instructions say when to use `liveness_engine: "tableau"` (a property the default engine rejects, nested temporal operators, `ENABLED`, fairness to prove such as a refinement property) and how to read a `liveness_violation` cycle.

### Fixed

- `ENABLED` of an action that refers to a bound variable or an operator parameter (`\A p \in P : ... => ENABLED Enter(p)`) in an invariant or in a `PROPERTY`'s initial-state or action part failed with "undefined variable": the action was evaluated without the binding. `ENABLED` inside a `LET`, under `<=>` or `CASE`, or inside a set comprehension failed with "ENABLED operator cannot be evaluated", and `ENABLED <<A>>_v` failed with "diamond action reached eval".

## [0.12.1] - 2026-10-01

### Changed

- The `tla-mcp` tool descriptions and server instructions now describe the `property_violation` outcome, `properties_checked` and the `liveness_engine` option, so MCP clients learn about them from the server.
- Documentation covers `--liveness-engine` and `PROPERTY` classification (new Liveness section in the CLI guide), and the MCP guide states schema version 2 and the `liveness_engine` option on `check_spec`, `validate_spec`, `list_invariants` and `replay_scenario`.

## [0.12.0] - 2026-10-01

### Added

- `--liveness-engine tableau` (MCP `check_spec`, `validate_spec`, `list_invariants`, `replay_scenario`: `liveness_engine: "tableau"`) checks liveness the way TLC does, by searching the product of the state graph with the tableau of the property's negation (#120). It checks any temporal property over state predicates and `[][A]_v` / `<<A>>_v` steps: disjunctions, nested temporal operators, negations, `IF` and implications over temporal formulas, conditions on the state, and `\A` / `\E` over constant sets. `PROPERTY` conjuncts are classified on their syntax as in TLC, and the `SPECIFICATION`'s temporal conjuncts other than `WF`/`SF` are enforced as assumptions. A property it cannot express (`ENABLED` or `WF`/`SF` inside it, `TLCGet`, `RandomElement`, the time built-ins) is reported before the state search as `liveness_property_error`. The default engine is unchanged.
- The liveness oracle runs its corpus under both engines; under the tableau engine 128 of its 133 TLC-confirmed cases agree with TLC and the other five are reported as errors. The tableau engine was also checked against TLC on 2600 random specifications and properties, with no false passes or false alarms.

### Fixed

- A `SPECIFICATION` conjunct that is temporal only below its top (`\E x \in S : <>[]P`, `P => <>Q`, `~<>[]P`, a call to an operator whose body is temporal) was folded into the initial predicate, which failed with an `init_error`. It is now treated as an assumption.
- An initial state that violates both a `[]P` conjunct and a state-predicate conjunct of a `PROPERTY` is reported as an invariant violation, as in TLC; it used to be reported as an initial-state violation.
- `scripts/liveness-oracle.sh` classified TLC's "Invariant ... is violated by the initial state" as an initial-state property violation.
- The fairness summary of a liveness counterexample said `violated` for a fairness constraint whose action is never enabled on the cycle. It now says `satisfied` unless the cycle really violates the constraint.

## [0.11.1] - 2026-09-29

### Fixed

- Liveness checking no longer overflows the stack on large state graphs (#120). The strongly connected component search recursed once per state, so a long chain of states aborted the process: around 70,000 states from the command line and fewer inside the MCP server or a test thread. It now keeps its own stack, and a 500,000-state chain checks in about a second.

## [0.11.0] - 2026-09-27

### Fixed

- A state outside the cfg `CONSTRAINT` is now checked against the invariants, as TLC does, and only its successors are skipped. An invariant that failed only on such a state used to pass.
- A step into a state outside the `CONSTRAINT` now counts toward whether a `WF`/`SF` action is enabled, as in TLC, so a behavior that stalls where such a step is possible is unfair. Liveness under a `CONSTRAINT` used to report such stalls as violations.
- `--continue` no longer stops at the first action property violation; like TLC's `-continue`, it records every one (`violations_by_property`). An initial-state property violation still stops the check, as in TLC.
- `--json`, `--trace-json` and `--save-counterexample` output escape every string, including record keys, action names and the spec path. An error message containing a newline, a string key containing a tab, or a path containing a quote used to produce invalid JSON.
- Under `--continue`, `--json` reports `"status": "property_violation"` when only action properties were violated, and MCP `check_spec` lists the violations per invariant and per property (`stats.violations`).

### Changed

- A cfg `PROPERTY` is now checked the way TLC checks it, conjunct by conjunct (#120):
  - A state predicate `P` is checked on the initial states only and reported as "violated by the initial state". It used to be checked as `[]<>P`.
  - `[]P` with a state predicate `P` is checked as an invariant named after the property. It used to be a config error.
  - `[][A]_v` is checked on every transition and reported as an action property violation. It used to be a config error.
  - A bounded `\A x \in S` distributes over these, so `\A x \in S : []P(x)` is an invariant and `\A x \in S : [][A(x)]_v` an action property.
- With a cfg `SPECIFICATION`, the specification's temporal conjuncts other than `WF`/`SF` are assumptions, as in TLC, and are no longer checked as properties. They do not yet restrict the checked behaviors, so a liveness violation reported under such a specification may be one the assumption excludes; a warning says so.
- Without a cfg that defines the behavior, the temporal conjuncts of `*Spec` definitions are still checked under `--check-liveness`, now with a deprecation warning.
- A cfg `PROPERTY` whose name ends in `Spec`, listed without a cfg `SPECIFICATION`/`INIT`/`NEXT`, is now classified like any other property (its `WF`/`SF` conjuncts stay assumptions, as the module's `*Spec` extraction already applied them). A conjunct that cannot be checked is a config error; it used to be dropped silently while the rest of the property passed.
- A `PROPERTY` is normalized before it is classified, so more shapes TLC accepts are checked instead of rejected:
  - operators and `LET` definitions with temporal bodies are expanded, including parameterized ones (`\A i \in S : Safe(i)` with `Safe(i) == [](x # i)`) and tuple binders (`\A <<i, j>> \in S \X S : ...`);
  - `[][]P` and `<><>P` collapse, and negation is pushed through `[]`, `<>`, `/\`, `\/`, `=>` and quantifiers (`~<>P` is checked as `[]~P`);
  - an antecedent or `IF` condition that does not depend on the state is moved inside the temporal operators (`\A i \in S : (i = 1 => <>P)`), and `~(IF c THEN A ELSE B)` becomes `IF c THEN ~A ELSE ~B`. A condition counts as depending on the state when it refers to a variable, `ENABLED`, `TLCGet`, `RandomElement` or the time, directly or through definitions; a temporal formula guarded by such a condition (`P => []Q`) is still a config error.
  - A quantifier around a temporal formula must range over a set that does not depend on the state; TLC rejects such a property and tla-rs now does too instead of checking it state by state.
- Subscripts of `[A]_v`, `<<A>>_v`, `WF_v` and `SF_v` can be any expression: `[A]_(x + y)`, `[A]_<<x, y>>`, `[A]_[a |-> x]` and `WF_<<x, y>>(A)` parse. They used to make the parser drop the definition.
- The subscript of a quantified action property may depend on the bound variable, and `ENABLED` can be used in initial-state and action `PROPERTY` parts.
- A disjunction in a `PROPERTY` with a disjunct that is not a liveness property (`x = 1 \/ <>P`, `[]P \/ []Q`) is a config error; checking each disjunct separately would report violations TLC does not. A disjunction of liveness properties is still checked as their conjunction, which can only over-report.
- A property's `[]P` conjuncts are checked as one invariant, so `--list-invariants` and `--continue` report the property once.
- A warning notes invariants checked only because of their `Inv`/`TypeOK`/`NotSolved` name when a cfg has no `INVARIANT` section; TLC checks none of them. tla-rs keeps checking them.
- Violations name the property: a liveness violation reports the `PROPERTY` (or legacy `*Spec`) definition name instead of an internal dump of the formula.
- The MCP output schema is version 2. `check_spec` has a `property_violation` outcome (`kind` `init` or `action`), `liveness_violation.property` is the property name, and an `ok` outcome lists `properties_checked`.

### Added

- `--json` and the human-readable summary list the properties checked on success (`properties_checked`). A property with violations recorded under `--continue` is not listed.
- The safety parts of a `PROPERTY` are checked on states and transitions outside the `CONSTRAINT` too, as in TLC.
- 64 TLC-confirmed oracle cases for the property classes, their normalization, disjunctions, expression subscripts and their interplay with `CONSTRAINT` (C55–C118); the corpus now has 122 cases. The oracle's independent lasso validator now expands `LET` definitions and `IF` over temporal formulas.

## [0.10.2] - 2026-09-25

### Fixed

- Liveness checking no longer passes properties that TLC shows are violated (#120).
  - `P ~> Q` is now checked from every reachable `P ∧ ¬Q` state. Previously only a `P` state inside the same strongly connected component as the fair `¬Q` cycle counted, so `(x = 0) ~> (x = 2)` passed when `x = 0` held only before the cycle.
  - A cycle that is fair to `SF_v(A)` is now found inside a component that enables `A` but never takes it. Previously the whole component was skipped.
  - `WF_v` and `SF_v` now honor the subscript: only `A` steps that change `v` count, so `WF_x(A)` is vacuous for an `A` that never changes `x`.
  - `\E x \in S : []<>P(x)` is checked as `[]<>(\E x \in S : P(x))` instead of being dropped.
- Fairness written in other `*Spec` definitions no longer leaks into a check. When a cfg defines the behavior with `SPECIFICATION`, fairness comes only from that definition. With `INIT`/`NEXT` there is no fairness, as in TLC, and a warning says when fairness defined in the module is not applied.
- `<>P` is no longer checked as `[]<>P`. A fair behavior that passes through `P` and then cycles through `¬P` states satisfies `<>P`; it used to be reported as a violation.
- `[](P => <>Q)` with state-level `P` and `Q` is checked as `P ~> Q` instead of failing with "temporal operator reached eval".
- Every liveness counterexample satisfies the specification's fairness: the reported cycle passes through a witness for each fairness constraint.

### Changed

- A cfg `PROPERTY` conjunct that the liveness checker cannot represent is now a config error instead of being silently dropped, which reported it as satisfied. This covers a state invariant `[]P` used as a property conjunct (use `INVARIANT`), `WF`/`SF` formulas, action-level formulas, and `\E` over temporal bodies other than `<>Q` and `[]<>Q`. A disjunction of properties is still checked as the conjunction of its disjuncts, which can report a violation that does not exist but never misses one.

### Added

- A liveness oracle of 58 spec/property cases whose expected verdicts come from running Java TLC, checked in CI without Java (`tests/liveness_oracle.rs`). Every counterexample on a case that agrees with TLC is re-checked by an independent lasso validator, and `scripts/liveness-oracle.sh` re-verifies the verdicts against a local `tla2tools.jar` (#121).
- The liveness benchmark now checks a liveness property. It previously registered none, so it measured only the safety search (#121).

## [0.10.1] - 2026-09-23

### Fixed

- The warning for `/` no longer claims that TLC evaluates `/` as real division (#119). TLC cannot evaluate real division: `/` is undefined under `EXTENDS Integers` and fails under `EXTENDS Reals`. The warning now says that `/` is real division in TLA+'s Reals module, which TLC cannot evaluate and tla-rs does not support. Real-number support was closed as not planned (#110).

## [0.10.0] - 2026-09-23

### Added

- User-defined infix operators (#101). A definition such as `a \oplus b == a + b` defines a two-argument operator for any `\name` symbol. Defining `\oplus`, `\ominus` or `\o` shadows the built-in bag or sequence operator within the module, as in TLC. User operators share one precedence (additive, left-associative) and must be defined before they are used.

## [0.9.9] - 2026-09-23

### Fixed

- `A \X B \X C` now produces flat triples, as in TLC (#103). It produced nested pairs, so `<<1, 2, 3>> \in ({1} \X {2} \X {3})` was FALSE. Explicit nesting `A \X (B \X C)` still yields `<<a, <<b, c>>>>`, and two-way products are unchanged.

## [0.9.8] - 2026-09-22

### Added

- A warning when a boolean definition with a non-invariant name is never checked (#99). Only definitions named `Inv*`, `TypeOK*` or `NotSolved*`, or listed under `INVARIANT`, are checked, so a well-formed invariant with another name was silently skipped. The warning now also fires when other invariants are checked. It ignores definitions that are used elsewhere, contain primes or temporal operators, or mention no state variable.
- `scripts/regression-sweep.sh` compares a baseline build against the current one over a local sample corpus and reports the specs whose output changes (#116).

## [0.9.7] - 2026-09-22

### Fixed

- Deeply nested specs no longer overflow the stack during liveness-context evaluation, recursive function definitions, or next-state enumeration (#113). These recursions now use the same growing stack as expression evaluation.

## [0.9.6] - 2026-09-21

### Fixed

- Deeply nested specs no longer overflow the stack in debug builds (#112). The evaluator grew its stack too late when a single evaluation level used more than 32 KB, which large quantifier frames do in debug builds.

## [0.9.5] - 2026-09-21

### Added

- A one-time warning that `/` is treated as integer division, like `\div` (#98). The warning's wording was corrected in 0.10.1.

## [0.9.4] - 2026-09-20

### Added

- `--symbolic-integers` can be enabled from a cfg with `SYMBOLIC_INTEGERS TRUE` and from the MCP `check_spec` tool with `symbolic_integers` (#104).
- `--max-powerset`, `--max-permutations` and `--max-subbag` set the limits on eagerly enumerating `SUBSET`, `Permutations` and `SubBag`. The defaults stay 20, 10 and 20 (#100).

### Fixed

- A defined operator can be primed (#107). `Op'`, and any parenthesized `(expr)'`, primes every state variable in the expression and leaves constants and bound names unprimed, as in TLC. It used to fail with "prime can only be applied to variable".

## [0.9.2] - 2026-09-19

### Added

- `--symbolic-integers` makes `Nat` and `Int` infinite sets, as in TLC (#97, #93). Membership works directly and through set operations such as `Nat \ {0}` and `[D -> Nat]`, enumerating them is an error, and `IsFiniteSet(Nat)` is FALSE. Without the flag, `Nat` and `Int` stay bounded to `0..100` and `-100..100`. The official `Voting` and `Paxos` examples now use a bounded `Ballot`.
- A warning when a run checks no invariants but the module has boolean definitions that look like invariants (#99, extended in 0.9.8).

### Fixed

- `\div` and `%` use floored division for negative operands, as in TLA+ and TLC (#94). Integer overflow is an error instead of silently wrapping (#96).
- The MCP `check_spec` result includes parser warnings, so an invariant whose body failed to parse is no longer invisible (#102).
- With `--continue`, the JSON `status` reports the recorded violations instead of `ok` (#95).
- The release workflow fails when publishing to crates.io fails, instead of reporting success (#91).

## [0.9.0] - 2026-09-06

### Added

- Refinement checking: `--check-refinement ALIAS` verifies `Spec => ALIAS!Spec` for a non-parameterized `INSTANCE` alias (#22). During the concrete BFS, every initial state's abstract image (via the refinement mapping) must satisfy the abstract `Init`, and every concrete transition must satisfy the abstract `Next` or leave the abstract image unchanged (a stutter — an internal step the abstract spec cannot observe). The abstract module's `Init`/`Next` are found by canonical name (`Init`/`Next` or `<Prefix>Init`/`<Prefix>Next`); a violation is reported with a counterexample trace. The stutter comparison covers every abstract variable, including those left to TLA+'s implicit same-name substitution rather than named in a `WITH` clause.

- Regression coverage for a parameterized `LET` operator defined and called on the right-hand side of a next-state assignment (`x' = LET add10(a) == a + 10 IN add10(10)`, #70). The construct already resolves as of the 0.8.0 walker; this pins the behavior with a dedicated test.

### Fixed

- `<` immediately followed by a digit is now the less-than operator, not a proof-step token (#89). The lexer recognised `<digits` as a proof step with an *optional* closing `>`, so `x<5` (valid TLA+ for `x < 5`) was mis-tokenized and the comparison silently dropped — which could hide a real invariant violation as a clean pass. A proof step now requires its mandatory closing `>` (`<3>`); `x<5` lexes as `x < 5`.

- `TLA_ENGINE=inference` now applies in the scenario, interactive, and validate paths, not only in `check()` — the engine selection is set once from configuration before any mode runs (#79). The selection is also scoped so a run that sets it no longer leaks the choice into a later state generation on the same thread.

## [0.8.0] - 2026-08-31

### Changed

- State generation now uses a continuation-passing walker over the next-state relation, replacing the candidate-inference engine. The old engine inferred a set of candidate values per primed variable and filtered their cross product, which can only ever *reject* a successor — so any shortfall in the inference produced too few successors and a silent false pass. Concretely, the walker reaches successors the old engine dropped: a primed variable whose value depends on another primed variable (`a' \in S /\ b' = a' + 10`), on an operator argument, or on an `IF`/`CASE`; initial states reached only through `\E`/`IF`/`LET`; and it attributes every transition to the action that produced it, including actions quantified as `\E rm \in RM : A(rm) \/ B(rm)` (the old engine could reach these states but is needed for fairness/liveness to know which action fired). On the corpus the walker also runs faster (TwoPhase 5RM ~0.35s vs ~0.54s). Pass `TLA_ENGINE=inference` to select the previous engine for one release; it will be removed after that.

- A variable that an action leaves unassigned is now a reported error naming the variable and the action, matching TLC ("The variable x was not assigned a value"). Previously such a successor was silently dropped: `Next == (x' = 1 - x) \/ UNCHANGED <<x, y>>` where the first disjunct forgets `y'` explored only the stutters of the second disjunct and reported a clean run, hiding that the intended action is malformed — a false pass. Pass `--allow-unassigned-stutter` to recover the old lenient behaviour, which treats an unassigned variable as an implicit `UNCHANGED` of that variable.

- Conjuncts of an `Init` or next-state predicate are now evaluated in order, so a guard that reads a variable before the conjunct that assigns it is an error, matching TLC ("the identifier x is undefined"). `Init == x > 0 /\ x \in 1..3` must be written `x \in 1..3 /\ x > 0`. The previous candidate-inference engine was order-insensitive and accepted the guard-first form; specs that relied on that now report the undefined variable instead. Writing the assignment (`x = e` / `x \in S`, or a primed assignment in `Next`) before any guard that reads the variable works unchanged.

- Operator definition bodies are shared via `Arc`, so resolving a parameterized `LET` or an instance operator no longer deep-clones the whole definition map per call — an ~18-42x speedup on specs with a large definition set and many such calls per state.

- Parsing a large module is no longer quadratic. Line and column for diagnostics were resolved by rescanning the source from the start on every token; a precomputed line-start index (binary search) makes it linear. A ~96k-line module drops from ~26s to ~0.3s in `--validate`.

### Fixed

- A `LET`-local definition now shadows a same-named top-level operator, as TLA+ lexical scoping requires. `LET G(n) == 0 IN G(x)` with a top-level `G(n) == 1000` previously used the top-level `1000` on both engines — the parser inlined operator applications from the top-level definitions without tracking `LET` scope, a silent wrong result (spurious violation or false pass). The zero-argument form (`LET c == 0` over a top-level `c`) was affected too.

- A parameterized `LET` operator (`LET F(x) == body IN ... F(...)`) now resolves. The parser encoded it as a marker that no evaluator consumed, so both engines errored with an undefined variable. It resolves in invariants and guards on both engines; the walker additionally enumerates it in a next-state assignment (`x' = F(x)`), which the inference engine cannot.

- Substitution is capture-avoiding. Substituting an argument whose name collides with a bound variable inside the target (`Op(c)` where the body binds `c`, as in `{c \in S : c # author}`) no longer captures it into `c # c`. This affected operator inlining in the walker and `WITH` substitutions in module instantiation; a bound variable is now alpha-renamed when a replacement would capture it.

- An equality between two primed variables assigns whichever side is unbound. `x' = 1 /\ x' = y'` binds `y' := 1` and reaches the successor instead of evaluating the still-unbound `y'` as a constraint and aborting.

- An indexed next-state constraint whose index is outside the value's domain — `f' = g /\ f'[k] = v` with `k` not in `DOMAIN g` — is reported as an out-of-domain access, not silently pruned as an unsatisfiable constraint.

- An identifier beginning with `_` (`__n`, `Bump(__n)`, `\E __p \in S`) now lexes as an identifier. The lexer had read every `_` as the standalone placeholder token, so a leading-underscore name became a placeholder followed by an identifier and the enclosing definition was discarded. A bare `_` and the `[A]_v` / `<<A>>_v` subscripts (where `_` follows `]` or `>>`) are still the placeholder.

- A `LET`/`IN` expression as an item of a conjunction or disjunction list no longer swallows the next bullet. `/\ x = LET f == 6 IN f` followed by `/\ y = 0` is two conjuncts; the next bullet, aligned at the list column, ends the `LET` body, matching TLA+'s alignment rule. Previously the body absorbed the following item.

- A set-image comprehension may bind more than one variable — `{e : x \in S, y \in T}` — ranging over the product of the domains. The parser previously stopped at the first comma and discarded the operator.

### Added

- `--allow-unassigned-stutter` treats a variable an action leaves unassigned as `UNCHANGED` instead of raising an error.

- `TLA_ENGINE=inference` selects the previous candidate-inference engine for one release.

## [0.7.0] - 2026-08-03

### Fixed

- A next-state or initial-state predicate that draws a variable from a set the checker cannot enumerate is now reported instead of passing vacuously. `Next == x' \in Seq({1,2}) /\ Len(x') = 1` reaches `<<1>>` and `<<2>>`, so a `Len(x) = 0` invariant is violated — but the enumeration error was discarded, no candidates were produced, the collector fell back to the variable's current value, and the run reported one state and no errors. The error now names both the variable and the source that could not be enumerated. Membership that is only a *check* is unaffected: in `x' = <<1>> /\ x' \in Seq({1,2})` the equality still supplies the successor and the `\in` is evaluated as a test. TLC rejects the first form too ("the right side of \in is not enumerable").

- `[f EXCEPT ![a] = e1, ![b] = e2]` now means `[[f EXCEPT ![a] = e1] EXCEPT ![b] = e2]`, as TLA+ defines it: `@` in a later update sees the earlier updates, and each update's key path is validated against the accumulated result. Previously both read from the original function, so `[<<1,2>> EXCEPT ![1] = 9, ![1] = @ + 1]` gave `<<2, 2>>` where TLC gives `<<10, 2>>`. Reading the stale value also let an earlier update replace a subterm with a function of a different domain while a later update still validated against the original, which could build a value whose layout did not match its domain and therefore compared unequal to its own equal — breaking state dedup.

- A bare identifier from a cfg or `--constant` model-value set can now be named directly in spec and `--scenario` expressions (`step: st'[rm1] = "prepared"`). It previously resolved as an undefined variable, and the string form `"rm1"` no longer matches because a model value is not a string. A model value is never bound over an existing name — an operator (including one from an `EXTENDS`ed module or defined later in the file), a variable, a constant, or a standard-library binding such as `Nat` keeps its meaning, since the environment is consulted before definitions and binding over one of these would silently change what a spec means.

- Model values are now a distinct kind of value instead of being stored as strings, matching TLC. Previously a `CONSTANT Node = {n1, n2}` produced the same values as the strings `{"n1", "n2"}`, so `Cardinality(Node \cup {"n1","n2"})` was 2 where TLC gives 4, and `[n \in Node |-> "idle"]` compared equal to `[n \in {"n1","n2"} |-> "idle"]`. Because conflating two distinct values merges two distinct states, the BFS silently skipped reachable states: a spec whose successors range over `{n1, "n1", n2, "n2"}` explored 4 states instead of 16 and still reported `No errors found` — a false pass. Model values now render bare (`(n1 :> "idle" @@ n2 :> "idle")`) rather than quoted, and carry a `__model` tag through trace JSON so they round-trip.

- A next-state relation that constrains a sequence element by literal index — `x'[1] = 5 /\ x'[2] = x[2]` — no longer silently yields zero transitions and reports `No errors found`. `Expr::TupleAccess` stores a 0-based index and evaluation compensates with `idx + 1`, but candidate inference pushed the raw 0-based value as a function key, so the inferred successor never matched and the action appeared disabled. The record form (`x'.a = 5`) was unaffected, which is why this went unnoticed. This was a false pass: the violation the spec reaches was never reported.

- `EXCEPT` now works on sequences. `[<<10,20>> EXCEPT ![1] = 9]` previously failed with `cannot access into this value`; it now returns `<<9, 20>>`, including `@` in the replacement expression, multiple updates in one `EXCEPT`, and nested paths in both directions (`[s EXCEPT ![1].a = 4]`, `[r EXCEPT !.s[2] = 9]`). Nested record updates through a multi-step path also work now — the top-level record case previously rejected any path longer than one field with `invalid record update path`.

- `:>` and `@@` now have the correct relative precedence. Both were parsed at one shared level alongside `+` and `\cup`, so `1 :> 10 @@ 2 :> 20` associated as `((1 :> 10) @@ 2) :> 20` and failed to evaluate. TLA+ puts `@@` at level 6 and `:>` at 7, so `:>` binds tighter than `@@` and both bind looser than `..`, `+` and `\cup`; `@@` is left-associative. Writing the expression with redundant parentheses is no longer necessary.

- A record, a sequence, and the same function written with `:>` are now one value, as they are in TLA+. Previously `Value` derived structural equality over three separate variants, so `[a |-> 1, b |-> 2]`, `("a" :> 1 @@ "b" :> 2)` and `[i \in {"a","b"} |-> ...]` were three different values: `Cardinality({rec, frec})` was 2 where TLC gives 1, and a spec reaching the same function three ways explored 3 states where TLC finds 1. Functions are now canonicalised on construction from their domain — domain `1..n` (including empty) is laid out as a sequence, a non-empty all-string domain as a record, anything else as a map — so the derived `Eq`/`Hash` that the BFS uses for state dedup are correct by construction. Records and sequences are consequently accepted in `[S -> T]` and `[f: T]`, found by witness search (`\E f \in [S -> T] : f = rec`) and `CHOOSE`, and interchangeable across field access, `DOMAIN`, application, `EXCEPT` and the `Sequences` operators. Fixes #69.

  Display follows suit and now matches TLC: `("a" :> 1 @@ "b" :> 2)` prints as `[a |-> 1, b |-> 2]`, `(1 :> 10 @@ 2 :> 20)` as `<<10, 20>>`, and the empty function as `<<>>` rather than the unparseable `()`. Presentation is decided separately from identity, so a function whose keys are strings but not TLA+ identifiers still prints in `:>` form (`("a b" :> 1 @@ "x-y" :> 2)`) instead of the unparseable `[a b |-> 1, ...]`.

- Symmetry reduction no longer permutes only part of a value. `collect_elements_in_order` visited function keys and values but record values only, and `apply_mapping_to_value` permuted function keys but not record keys — so for record-shaped state the permutation was applied to a proper subset of the value. That is not a group action and could merge states that are not symmetric images of each other. Records are now traversed and permuted as the functions they are, and a permuted function is re-canonicalised because permuting a key can change the domain shape.

- `--symmetry` / cfg `SYMMETRY` now rejects a set whose members are not all model values, matching TLC ("Symmetry function must have model values as domain and range"). Symmetry reduction is sound only over uninterpreted, pairwise-distinct elements; a set of strings has neither property guaranteed, and tla-rs previously reduced such a set silently. This precondition was not expressible before model values became a distinct kind.

- Bag operators now accept a bag in any layout. `IsABag`, `BagUnion` and everything routed through `eval_fn` pattern-matched `Value::Fn`, so a bag over a `1..n` or all-string domain — including `EmptyBag` — was rejected.

### Added

- `test_cases/should_pass/tlc_conformance_functions.tla` pins 55 function/record/sequence identity questions whose expected answers were taken from an actual TLC 2.19 run rather than from reasoning about the spec. 31 of the 55 were answered incorrectly before this release.

- `test_cases/should_pass/model_value_conformance.tla` does the same for 25 model-value questions, likewise answered by a real TLC run.

### Changed

- A membership test resolves its element type once rather than once per element. `q \in Seq(S)` and `s \in SUBSET S` evaluate `S` a single time when it is an ordinary set expression, and recurse into it only when it is itself structural (`SUBSET`, `Seq`, `[D -> R]`, `[f: T]`). Evaluating it per element made `q \in Seq(Msgs)` — the most common shape of TLA+ type invariant — cost time linear in the sequence length at every state, and it also meant an undefined name in the element type went unevaluated whenever the sequence or set was empty, so `q \in Seq(Msg)` with `Msg` misspelled and `q = <<>>` reported a clean run instead of an error.

- Set membership is now decided in one place. `\in` and `\notin` were implemented four times over — twice in the main evaluator and twice in the context evaluator used by `ENABLED` and the liveness pass — and the two pairs did not agree: the context copy tested `SUBSET` by enumerating and comparing, and accepted only a sequence layout for `Seq(S)`. All four now delegate to the single recursive `in_set_symbolic`, so a membership test gives the same answer wherever it appears. `Seq(S)` also recurses into its element type instead of enumerating it, which is what makes `Seq` of a structural set work.

- The recursive-function evaluator no longer carries its own copy of the function-application logic; it now calls the shared `apply_fn_value` helper, so applying a record inside a recursive function definition (`f[s \in SUBSET (DOMAIN r)] == ... r[k] ...`) behaves the same as everywhere else.

- **Machine-readable trace format changed for functions over a `1..n` domain.** Because such a function now canonicalises to a sequence, a variable like `[i \in 1..3 |-> 0]` serialises in `--trace-json`, `--save-counterexample` and the MCP `json` field as a bare array (`[0, 0, 0]`) rather than the tagged key/value list (`[{"key": 1, "value": 0}, ...]`) used before. A record (non-empty string domain) still serialises as a JSON object, and a general function as the tagged list, so the encoding now mirrors the canonical value kind. Consumers that parsed the old shape for indexed functions must be updated.

### Known issues

- Model checking is modestly slower than 0.6.x on function-heavy specs — about 13% on TwoPhase with 5 resource managers — because canonicalising every function on construction and unifying the membership path added per-state work. The cause has not been isolated to a single site; it is being addressed by the state-generation rewrite tracked for the next release, whose prototype is faster than 0.6.x on the same specs.

## [0.6.11] - 2026-07-15

### Added

- `tla` and `tla-mcp` now support `--version` (and `-V`), printing the package version and exiting 0. Previously neither binary could report its own version — `tla --version` failed with `unknown option: --version`, so verifying which build was installed (e.g. after a Homebrew upgrade) meant comparing the binary's SHA256 against the release asset. `tla --help` now lists the flag, and `tla-mcp` handles it before starting the stdio server. Fixes #67.

### Changed

- `tla-mcp` now rejects an unrecognized option instead of ignoring it and starting the stdio server. Previously every argument except `--version`/`-V` fell through to the MCP handshake, so a typo like `tla-mcp --verison` produced no output and appeared to hang when run from a terminal (the server was waiting on stdin), while the same typo on `tla` exits 1 with `unknown option`. Both binaries now report an unknown option the same way. The version check is also anchored to the first argument, so a `--version` occurring elsewhere in the command line — including after a `--` separator — no longer suppresses the server. Positional arguments are still ignored.
- `tla` no longer consumes an option as the value of a preceding value-taking flag. Previously `tla --symmetry --version` silently registered `--version` as a symmetry constant name and then failed with an unrelated `no spec file provided`, never printing the version; `--max-states`, `--max-depth`, `--count-satisfying`, `--config`, and every other flag taking a value accepted the following token just as blindly. A token starting with `-` is now always treated as an option, so the flag reports its own missing value (`--symmetry requires a constant name`) instead. Values that merely contain a leading minus, such as `-c start_val=-5`, are unaffected.

## [0.6.10] - 2026-07-14

### Added

- `<>[]P` (stable-eventually, "eventually always") is now checked instead of being silently dropped. Previously the temporal-property extractor emitted a warning and discarded the inner expression, so a `SPECIFICATION`/cfg `PROPERTY` of the form `<>[]P` made `check_spec` return a vacuous `ok` without checking anything. The property is now dispatched to a dedicated analysis: `<>[]P` is violated exactly when a reachable fair cycle revisits a `¬P` state, and holds when every fair behavior eventually reaches `P` and stays there.

### Fixed

- Liveness counterexamples now report a real cycle whose steps are actual transitions, instead of the recurrent SCC's state-set rendered in an arbitrary order with fabricated `-->` arrows. The checker extracts an ordered cycle by following genuine edges back to a witnessing state (preferring real progress over the always-present stutter self-loop, and falling back to the minimal single-state cycle when stuttering is the only recurrence). The fairness check still runs over the full recurrent set, so detection is unchanged — only the displayed trace is now faithful. Fixes #64.
- Weak/strong fairness (`WF_v(A)` / `SF_v(A)`) now treats fairness as being about `⟨A⟩_v ≡ A ∧ (vars' ≠ vars)` rather than about `A` merely admitting a stuttering step. Previously, when a fair action allowed a stutter (e.g. `A == x' \in {x, x+1}`), the checker counted the `x'=x` self-loop as "A taken" and treated a stutter-forever cycle as fair, reporting a spurious `liveness_violation` for a property that actually holds under weak fairness. Both sides of the fairness check now ignore stuttering steps: an action is "taken" only on a state-changing edge, and "enabled" for fairness only when a state-changing successor satisfies it (so weak fairness on a pure-stutter action is correctly vacuous rather than spuriously forcing progress). Fixes #63.
- Liveness checking now models the implicit stuttering that `[][Next]_vars` always permits, matching TLC. Previously the SCC analysis walked only explicit transitions, so a state whose sole successor was an *unfair* action was wrongly treated as forced to take it, and infinite stuttering at a non-deadlock state was never considered a behavior. A liveness property whose satisfaction depends on progress being forced — `<>P` with no fairness, or a consumer that can stall forever while only an unfair action is enabled — could therefore return a false `ok`. The liveness graph now adds an implicit stutter self-loop to every state; the existing weak/strong fairness filtering discharges the spurious cycles (a stutter-only cycle is rejected wherever a fair action is enabled), so only genuinely stuck states survive as violations. Modeling a stalling agent no longer requires an explicit `\/ UNCHANGED vars` disjunct.

## [0.6.7] - 2026-07-13

### Fixed

- A temporal `PROPERTY` referenced from a cfg file (e.g. `Eventually1 == <>(x = 1)`) is now routed to the liveness checker instead of being evaluated as a state predicate. Previously the cfg loader pushed the raw property body into the liveness property list without unwrapping its temporal operator, so the checker handed a live `<>`/`~>`/`[]<>` node to the evaluator and aborted with "temporal operator `<>` (eventually) reached eval" — making liveness checking unreachable through a cfg `PROPERTY` (and the `check_spec` MCP tool) even with liveness enabled. cfg properties now pass through the same temporal normalization as the `SPECIFICATION` and parser paths, and quantified temporal properties (`\A s \in S : P(s) ~> Q(s)`) alone are enough to trigger the liveness pass.
- A cfg `PROPERTY` whose definition name ends in `Spec` (e.g. `EventuallySpec == <>(x = 1)`) is no longer extracted into the liveness list twice. The parser already pre-extracts fairness/liveness from any `*Spec`-named definition, and the cfg path now skips re-extraction for those names, matching the `SPECIFICATION` path.
- An existential temporal property `\E i \in S : <>Q(i)` is now checked instead of being silently dropped. It is normalized to the equivalent `<>(\E i \in S : Q(i))` liveness property. Existential temporal shapes that do not reduce this way (e.g. `\E i \in S : P(i) ~> Q(i)`) now emit a warning rather than vanishing without notice, and cfg-application warnings are surfaced through the loaders (both the CLI/library `prepare_from_path` and the MCP runner) instead of being discarded.

## [0.6.6] - 2026-07-06

### Added

- Headless browser smoke test for the exported explorable demo's explorer JavaScript. A Playwright test drives the real embedded wasm engine in Chromium and asserts the runtime behavior the Rust render test can only check as string scaffolding: one action row per enabled-action group, a solo action's number-key hotkey firing the transition and advancing the state, `Backspace` stepping back, and a multi-variant group's hotkey expanding its variant sublist. Runs in a new `explorer-e2e` CI job that builds `tla` with the embedded wasm engine, exports a fixture demo, and runs the test against it.

## [0.6.5] - 2026-07-05

### Fixed

- Liveness checking now enforces `WF_vars`/`SF_vars` fairness against the actual recurring cycles instead of reporting them as violations. Previously a fair action that was continuously enabled but never taken produced a spurious `liveness_violation`, and a fairness check applied to the whole SCC missed unfair sub-cycles nested inside a larger SCC, so a `~>` property that holds under weak fairness could still be reported as violated. The checker now also inspects every violating sub-cycle within an SCC rather than only the first: a genuine fair counterexample is no longer missed when an unfair sub-cycle happens to be found first in the same SCC.
- Quantified fairness `\A s \in S : WF_vars(A(s))` (and the strong-fairness form) is now expanded into per-element constraints using the resolved constants, rather than leaking `WF_vars` into the initial-state predicate and aborting evaluation.
- A universally quantified leads-to property such as `\A s \in S : P(s) ~> Q(s)` now parses with the quantifier body extending across `~>` and is expanded into per-element properties, instead of failing with `undefined variable`.

## [0.6.4] - 2026-06-03

### Changed

- Explorable demo HTML: combinatorial action variants are no longer rendered as one button per concrete transition. When a named action's variants differ only in a few variables' next-state values (e.g. `Reboot == \E v \in 0..MaxTime : wallClock' = v`), the explorer factors them into the effect shared by every variant (shown once) plus one value picker per differing variable. A single varying variable fires on selection; several render as cascading dropdowns — choosing one narrows the others to co-occurring values — plus a "step" button, so a reboot that picks both an offline duration and a boot-time wall clock becomes two dropdowns instead of their cross-product. Groups that don't factor into clean `var = value` dimensions fall back to a capped variant list with "show all". The per-variable next-state values come from the transitions the engine already returns, so no engine change was needed.

## [0.6.3] - 2026-06-01

### Added

- Structural membership for record-type sets. `r \in [f1: T1, f2: T2, ...]` and the type-invariant idiom `vars \subseteq [f1: T1, ...]` are now checked structurally instead of by enumerating the right-hand side, so field types may be infinite — most importantly `Seq(T)`. Membership verifies the value is a record with exactly those fields and that each field value belongs to its type set, recursively (so `SUBSET S`, `[D -> R]`, and `Seq(T)` field types all compose). This unblocks the standard TLA+ type invariant for specs with sequence-valued record fields (e.g. message-queue models), which previously failed with "Seq(S) cannot be enumerated". `\notin` is handled symmetrically.
- cfg `CONSTANT` values and the CLI `-c`/`--constant` flag now accept tuple, record, and function literals: `<<1, 2>>` (tuple), `[hp |-> 100, mp |-> 50]` (record), and `d1 :> 1 @@ d2 :> 2` (function, left-biased on key collisions). All shapes nest inside one another and inside sets. Previously only integers, booleans, strings, model values, and sets were accepted, so specs ported from TLC that relied on function- or record-valued constants could not be configured without rewriting the spec. The set-of-functions form `[S -> T]` remains rejected with a clear error — it is a spec-level expression, not a concrete value.

## [0.6.1] - 2026-06-01

### Changed

- Explorable demo HTML (`--explorable` / `export_demo_html` with `explorable: true`): reworked the in-browser explorer for usability. Enabled actions are now grouped by name — a combinatorial action whose primed variable ranges over many values collapses into one expandable row with a variant count instead of flooding the page with one button per concrete transition. Top-level action rows map to MMORPG-style number-key hotkeys (`1`–`9`, `0`, `-`, `=`); a solo key fires its action, a group key expands it, and `Backspace` steps back. The actions panel is height-capped and scrollable so a large branching factor can't break the layout.

### Removed

- Dropped the explorer's Evaluate/REPL column — it only echoed variables already shown in the State panel. The `explore_eval` WASM binding remains available for embedders. The explorer is now a two-column State + Enabled-actions layout.

## [0.6.0] - 2026-05-29

### Changed

- Performance: state-space generation is substantially faster with identical results. Measured speedups (min of 3 runs): Two-Phase Commit ~2.5x (5 RMs 1.26s->0.50s, 6 RMs 9.22s->3.51s), N-Queens ~1.5x (N=4 0.59s->0.38s), and ~1.6x on the 409k-state TimeIntegrity example (63.9s->39.6s). Allocation churn roughly halved (dhat on N-Queens N=4: 7.74M->3.56M allocations). State counts and counterexample traces are bit-identical across all example and test specs. Four changes drove it: recursive function-application evaluation (no per-call vector), reference-counted collection values, skipping redundant candidate re-inference for actions whose primed variables are independent, and interning identifier and primed-variable names.

### Breaking

- The public `Value` enum now stores its collection payloads behind `Arc`: `Set(Arc<BTreeSet<Value>>)`, `Fn(Arc<BTreeMap<Value, Value>>)`, `Record(Arc<BTreeMap<Arc<str>, Value>>)`, and `Tuple(Arc<Vec<Value>>)`. Cloning a `Value` is now a reference-count bump rather than a deep copy. Pattern matches that bind these payloads now bind `&Arc<...>` (most read-only uses are unaffected via `Deref`); code that mutated or moved out the inner collection should use `Arc::make_mut` / `Arc::unwrap_or_clone`. New constructors `Value::set`, `Value::func`, `Value::record`, and `Value::tuple` wrap a plain collection.

## [0.5.5] - 2026-05-28

### Added

- `export_demo_html` MCP tool gained an `explorable` option (default `false`). When `true`, it embeds the wasm engine in the exported file — the same live in-browser state explorer as the CLI's `tla --present … --export-html … --explorable` — so an agent can hand a user a runnable explorer, not just a static walkthrough. The prebuilt `tla-mcp` release binary is now built with the `embed-wasm` feature so this works out of the box; a `tla-mcp` built without it returns a structured config error when `explorable` is requested.

## [0.5.4] - 2026-05-28

### Fixed

- Release workflow: the `Build WASM engine` job pinned `wasm-bindgen-cli` to a hardcoded version that mismatched the `wasm-bindgen` dependency CI resolved (the repo has no committed `Cargo.lock`), which failed the binary build and skipped the GitHub release for 0.5.3. The CLI version is now derived from the resolved dependency. The 0.5.3 crate was published to crates.io and npm; this release ships the prebuilt `tla`/`tla-mcp` binaries (with the embedded explorable-HTML engine) and the GitHub release that 0.5.3 missed.

## [0.5.3] - 2026-05-28

### Added

- `tla --present <manifest> --export-html <file> --explorable` embeds the wasm model-checking engine directly in the exported HTML, turning the offline walkthrough into a live state explorer (like interactive CLI mode, in the browser). The "Explore" tab steps through enabled actions from any state, shows live invariant results (`✓`/`✗` per spec invariant) at each state, and includes a REPL for evaluating TLA+ expressions against the current state. Requires building with `--features embed-wasm` (run `cargo make wasm` first to produce the `pkg/` artifacts that get inlined); the engine is base64-inlined and instantiated synchronously, so the file stays fully self-contained and works over `file://`. File-based `INSTANCE` modules are not available in-browser (single-file specs only).
- WASM bindings `explore_init` / `explore_next` / `explore_eval` / `explore_invariants` expose per-state stepping, successor enumeration, expression evaluation, and invariant checking to JS.

## [0.5.2] - 2026-05-27

### Fixed

- `action: <Name>` pinning in `replay_scenario` (and therefore `append_beat` / `validate_demo` beats and `--present` scenarios) could not match an action whose definition body is a top-level existential quantifier — `Op == \E x \in S: ...`. Those transitions were emitted unlabeled, so no `action: Op` line matched them and the user saw a misleading "no transition matches condition" even though the transition existed and was reachable. The action-name labeler descended through a top-level `\E` to name the inner body (which never equals the operator's stored body) before trying to match the whole `\E`; it now matches the whole existential against the operator definitions as a fallback. Affects the common `Action == \E p \in Procs: Step(p)` idiom. `available_actions` diagnostics and per-action stats now label these transitions by name as well.

## [0.5.1] - 2026-05-27

### Added

- Demo present mode. A demo manifest (JSON or TOML beside the spec) bundles named `variants` (spec + cfg / inline constant overrides) and ordered `beats`; each beat runs a `scenario` or a `replay` against one `variant` or several via `compare`, and checks `expect` / `expect_per_variant` assertions (`final:` / `all:` / `never:` / `step N:`).
  - `tla --present <manifest>` — guided TUI walkthrough: step beats, flip variants on compare beats, drop into live exploration mid-beat (`f`).
  - `tla --present <manifest> --validate` — non-interactive pass/fail report.
  - `tla --present <manifest> --export-md <file>` — generated, tested Markdown walkthrough.
  - `tla --present <manifest> --export-html <file>` — self-contained offline HTML walkthrough (side-by-side variant compare, step navigation, change highlighting, inline assertion results).
- Scenario `action: <Name>` / `action: <Name>; <predicate>` step kind pins a transition by action name, removing the need for a synthetic action-tag variable in specs.
- `tla-mcp`: `validate_demo`, `append_beat` (format-preserving — a `.toml` manifest stays TOML), `export_demo_doc`, and `export_demo_html` tools.
- `examples/time-integrity/` — a time-integrity alert state machine demo (3 variants, 4 beats; comparison beats + assertions), validated end to end.
- `default-run = "tla"` so plain `cargo run` resolves to the CLI.

### Fixed

- `tla-mcp`: `CheckStatsSummary.actions` and `.property_stats` were marked required in the generated output schema but omitted from responses whenever empty (any passing spec with no count properties), so strict MCP clients rejected every `check_spec` response with `-32602` "structured content does not match the tool's output schema". Both fields now carry `#[serde(default)]` and are correctly optional in the schema.
- `tla-mcp`: `append_beat` now persists a beat only when all its assertions pass; a beat that runs but fails an assertion returns status `failed` with the failing assertions and is not written.
- Scenario step predicates now resolve cfg constants (the matching env previously dropped them).
- `tla-mcp` exits on client disconnect, on SIGTERM/SIGINT, and on parent death (Linux `PR_SET_PDEATHSIG`) — prevents orphaned servers lingering for days.
- `scripts/install.sh` downloads to a temp file and atomically renames over the target, avoiding `ETXTBSY` and clobbering a running binary.

### Previously unreleased

v0.5.1 is the first published release since v0.4.3. The 0.4.4 and 0.4.5 changelog entries below were never tagged, so their changes ship here for the first time too (full detail in their sections):

- **0.4.5** — `tla-mcp` per-action transition counts (`CheckStatsSummary.actions`, sorted worst-first), `CheckSpecOutput.advisories` budget warnings (`max_depth > 100` / `max_states > 1_000_000`), and `docs/MCP_OBSERVABILITY.md`; `validate_spec`/`check_spec` tool descriptions now flag bounded vs. unbounded `Nat` / `Seq(T)` in `TypeOK` and document `max_seconds` as a soft bound checked between states.
- **0.4.4** — tuple-binding destructuring wherever a single-variable binder worked (quantifiers, set comprehensions, `CHOOSE`, function definitions; arbitrary nesting) and unbounded `CHOOSE x : x = e`; release and test builds no longer fail to link `tla-mcp` under `lto = "fat"` (lib `crate-type` narrowed to `rlib`, wasm adds `cdylib` on the command line).

## [0.4.5] - 2026-05-25

### Added

- `tla-mcp`: per-action transition counts in `CheckStatsSummary.actions`. Sorted descending by count so the worst offender is first — lets callers see at a glance which disjunct is driving state-space cost.
- `tla-mcp`: `CheckSpecOutput.advisories` array surfaces budget concerns before re-running. Currently warns when `max_depth > 100` or `max_states > 1_000_000`.
- `docs/MCP_OBSERVABILITY.md`: tracker doc for the broader observability roadmap (branching-factor estimator, progress streaming, symmetry static-check) — what's landed and what's deferred.

### Changed

- `tla-mcp` tool descriptions for `validate_spec` and `check_spec` now flag bounded vs. unbounded `Nat` / `Seq(T)` in `TypeOK`, document `max_seconds` as a soft bound checked between states (so it must be set well under the MCP client's timeout), and point at the rate × fanout projection workflow for stepping constants up safely.

## [0.4.4] - 2026-05-24

### Added

- Tuple-binding destructuring is now supported wherever a single-variable binder used to work. Each tuple binder is desugared at parse time to a synthetic name plus `LET` projections, so there are no AST or evaluator changes. Arbitrary nesting (`<<a, <<b, c>>>>`) works.
  - Quantifiers: `\E <<x, y>> \in S : P`, `\A <<x, y>> \in S : P`
  - Set comprehensions: `{<<x, y>> \in S : P}` and `{e : <<x, y>> \in S}`
  - `CHOOSE <<x, y>> \in S : P`
  - Function definitions: `[<<x, y>> \in S |-> e]`
- Unbounded `CHOOSE x : P` now handles the `x = e` pattern (returns `eval(e)` when `e` is independent of `x`) in addition to the existing `x \notin S` fresh-model-value pattern. General unbounded `P` still errors clearly. Unbounded `\E` / `\A` remain rejected — fundamentally not enumerable for explicit-state checking.

### Fixed

- `cargo test --release` and `cargo build --release --tests` no longer fail to link `tla-mcp`. The lib's `crate-type` was `["cdylib", "rlib"]`, which interacted with `lto = "fat"` to drop `JsonSchema` derive impls that the `#[tool_router]` macro in `tla-mcp` references. The lib now declares `crate-type = ["rlib"]` and wasm builds add `cdylib` on the command line via `cargo rustc --crate-type cdylib`. `Makefile.toml`, `.github/workflows/ci.yml`, and `.github/workflows/release.yml` were updated to match.
- `doctest = false` on the `[lib]` to avoid the related "same output filename" cargo warning when crate-types and tests are combined.
- Cleaned up three pre-existing clippy warnings in `src/checker.rs`, `src/export.rs`, and `tests/oracle.rs`.

## [0.4.3] - 2026-05-17

### Distribution

- `scripts/install.sh` — POSIX shell installer that detects platform (Linux x86_64, macOS x86_64, macOS arm64), fetches the appropriate prebuilt binaries from a GitHub release, **verifies SHA256 against the release's `SHA256SUMS` asset**, and drops them on the user's PATH. Flags: `--bin <tla|tla-mcp|both>`, `--version <tag>`, `--dir <path>`. Default install location is `$HOME/.local/bin`. Usable via `curl -fsSL https://raw.githubusercontent.com/fabracht/tla-rs/main/scripts/install.sh | bash`. Releases before v0.4.3 lack the `SHA256SUMS` asset and are rejected
- Release workflow now generates a `SHA256SUMS` asset (output of `sha256sum *` over the staged binary set) and attaches it to every GitHub release alongside the binaries
- `packaging/homebrew/tla-mcp.rb` — Homebrew formula installing both `tla` and `tla-mcp` from release binaries on macOS arm64, macOS x86_64, and Linux x86_64. Includes a `livecheck` block (`strategy :github_latest`) so `brew livecheck` and `brew bump-formula-pr` can detect new releases. Intended for a `homebrew-tla` tap repo (setup documented in `packaging/homebrew/README.md`); end users install with `brew install fabracht/tla/tla-mcp`
- README MCP "Install" section restructured to list all five paths (Homebrew, install script, cargo from crates.io, release binary download, `--path .` from a clone)

### Notes

- The formula in `packaging/homebrew/tla-mcp.rb` is a template pinned to the *previous* release (v0.4.2 here). On each new release, run `packaging/homebrew/README.md`'s SHA256-refresh recipe and commit the updated formula to the `homebrew-tla` tap repo. `brew bump-formula-pr` can automate the PR once the tap is established

## [0.4.2] - 2026-05-17

### Fixed

- Release workflow's `create-release` job no longer depends on `publish-npm`. The two are independent — a failed npm publish (e.g., expired or non-automation token) used to block the GitHub release page and binary asset uploads entirely. Now npm publish runs in parallel and its outcome is reported separately

## [0.4.1] - 2026-05-17

### Distribution

- Pre-built `tla-mcp` binaries are now produced by the release pipeline alongside `tla` for Linux x86_64, macOS x86_64, macOS arm64, and Windows x86_64. GitHub release assets are renamed to `tla-<platform>` and `tla-mcp-<platform>` to disambiguate
- README now advertises `cargo install tla-checker --bin tla-mcp` (no clone needed) as the primary install path for the MCP server, with the release-binary download and `--path .` workflows documented as alternatives

## [0.4.0] - 2026-05-17

### Added

- `tla-mcp` binary — Model Context Protocol server exposing the model checker as MCP tools for agentic clients (Claude Code, Cursor, etc.) over stdio transport. Four tools with versioned JSON schemas (`schema_version: "1"`):
  - `validate_spec` — parse + summary (vars, constants with resolved values, invariants, init/next presence)
  - `list_invariants` — detected invariant names (matches `Inv*`, `TypeOK*`, `NotSolved*`, plus cfg `INVARIANT` entries)
  - `check_spec` — full model checking with required `max_states` / `max_depth` / `max_seconds` budgets
  - `replay_scenario` — walk a spec step-by-step through a guided scenario (`step: <expression>` lines), returns per-step `StateSnapshot` + `changes`, or a failure with `available_actions` when no transition matches
- `tla_checker::mcp` module: schema types (`ValidateSpecOutput`, `CheckSpecOutput`, `StateSnapshot`, `TlaValue`, `StructuredError`), conversion helpers, and runner functions for direct library use
- `SpecSummary.constants: Vec<{ name, value }>` — `validate_spec` returns the spec's declared CONSTANTS with their resolved values (from cfg + input). Lets agents catch outlier constant values before launching a check that would have timed out
- `check_spec` requires a third budget `max_seconds: u64` (no default). The BFS loop and the liveness phase both check elapsed wall-clock time and return `status: "limit_reached"` with `limit: "max_seconds"` when the budget is hit. Previous behavior: long-running checks could exceed the MCP client's transport timeout, returning nothing structured
- `LimitKind::MaxSeconds` variant added to the schema; `CheckResult::MaxTimeExceeded(CheckStats)` variant added to the engine
- `check_spec` and `validate_spec` tool descriptions point at the validate-first workflow: call `validate_spec`, inspect `constants`, then `check_spec` with deliberate budgets
- `warnings` array on `validate_spec` and `list_invariants` responses — surfaces parser-tolerance warnings (silent operator-body skips that previously only printed to stderr) and unsupported temporal constructs (`<<A>>_v` diamond actions, `<>[]P` stable-eventually) dropped by the fairness extractor
- `parser::parse_with_warnings(input)` function returning `(Spec, Vec<Spanned<String>>)` for callers that want structured warnings; `parser::parse(input)` unchanged
- `CONSTRAINT` directive in cfg files is now honored — the checker prunes states where the constraint expression is false (matches TLC's `CONSTRAINT` semantics). Previously parsed but warned "not yet supported"
- `check_spec` MCP tool accepts `state_constraint: "<TLA+ expression>"` for inline state-space bounding without modifying the spec or cfg
- `CheckerConfig.state_constraints: Vec<Expr>` — the underlying field; populated either from cfg `CONSTRAINT` or library callers

### Fixed

- `SPECIFICATION` cfg directive now correctly extracts `WF_vars` / `SF_vars` / `<>` / `~>` from the referenced spec body. Previously, only definitions whose name ended in `Spec` were extracted by the parser; cfg `SPECIFICATION SomeOtherName` left temporal subexpressions in the init expression, where they crashed with "WF_vars cannot be evaluated as a state predicate"
- `collect_init` no longer pulls `WF_vars` / `SF_vars` / `Always` / `Eventually` / `LeadsTo` into the synthesized Init expression — these are temporal operators that must be routed to fairness/liveness, not to initial-state enumeration
- Temporal operator eval error messages now explain WHY the operator can't be evaluated and point at the correct cfg/spec structure
- **`<>P` (eventually) and `P ~> Q` (leads-to) liveness checks now use sub-SCC analysis** instead of treating the parent SCC as a single unit. Previous behavior: `check_leads_to` returned satisfied if `Q` held *anywhere* in the SCC, missing cases where the SCC contained sub-cycles staying in `!Q` forever. Now the check finds non-trivial sub-SCCs within the `!Q` (or `!P` for eventually) subset and reports a violation when one is reachable from a P-and-`!Q` state via `!Q` transitions. This catches classic starvation patterns (e.g., a reader/writer lock where the writer's `~>` is violated by an infinite reader-cycle within a larger SCC that happens to include a writer-active state)
- Leads-to violation reports now include the actual problematic sub-SCC as the cycle, not the full parent SCC. Previously the reported cycle would contain irrelevant `Q`-holding states
- **Leads-to violation now reports the sub-SCC the P-state actually reaches**, not just the first non-trivial sub-SCC in Tarjan order. When multiple non-trivial `!Q` sub-SCCs exist, the previous logic could report a cycle that is unreachable from any P-state while a real violation existed elsewhere. The reported cycle is now correct
- `max_seconds` budget is now enforced during the liveness phase, not just BFS. Previously, specs where BFS finished within budget but the liveness phase (forward-edge reconstruction + Tarjan + sub-SCC analysis) ran long could exceed the MCP client's transport timeout. Now the check fires at the top of the per-state edge loop and between liveness property checks
- `state_constraint` parse errors now include the source span pointing into the user's constraint expression. Previously the span was dropped
- `extract_fairness_and_liveness` now warns when it encounters `<<A>>_v` (diamond action) or `<>[]P` (stable-eventually) — both are silently dropped today but the warning surfaces the cfg-debug mismatch instead of leaving the user wondering why fairness wasn't applied
- `state_passes_constraints` no longer clones `base_env` on every state and every transition — the env is hoisted out of both loops and reused, matching the pattern used elsewhere in the BFS loop

### Performance

- Liveness checking now reuses forward edges collected during BFS exploration instead of recomputing successors via a second `next_states` pass over every reachable state. For specs with expensive `Next` evaluation this halves the per-state evaluation cost when `check_liveness` is enabled. Closes #36 (#38)

### Notes

- `check_spec` inputs `allow_deadlock` and `check_liveness` are `Option<bool>`: omit to defer to cfg directives (`CHECK_DEADLOCK`, `PROPERTY`), pass explicitly to override. The `symmetry` field appends to cfg `SYMMETRY` constants rather than replacing them
- README section on MCP mid-session reload: clients spawn server processes at startup; rebuilding doesn't hot-reload — restart the client (or open a new session) to pick up changes
- Constraint expressions are evaluated against unprimed variables (state predicates). They run at both initial-state enumeration and successor expansion, before symmetry canonicalization. `ACTION_CONSTRAINT` (transition predicate) remains unsupported and still warns
- `Spec::extract_fairness_and_liveness(&mut self, &Expr)` is now a public method on `Spec`, callable from both the parser (auto-extraction on `*Spec` definition names) and `apply_config` (when `SPECIFICATION` resolves to a non-`*Spec` name)
- `scc::compute_sccs_in_subset(graph, allowed: &HashSet<usize>)` — new public function running Tarjan over a filtered node set, used by the liveness checks to find sub-SCCs within `!P` / `!Q` partitions
- The liveness sub-SCC analysis is sound (any reported violation is real) and complete when the parent SCC is fair, but does not check fairness on the sub-SCC itself — a !Q sub-cycle that happens to be unfair will still be reported. In practice rare for typical specs; flagged here for future tightening
- `check_leads_to` and `check_eventually` now return `Result<Option<Vec<usize>>>` (Some = sub-SCC states forming the violating cycle, None = property satisfied), enabling accurate cycle reporting
- `Spec::extract_fairness_and_liveness` now returns `Vec<String>` of warnings (empty when nothing unexpected). Callers in the parser and `apply_config` collect and surface these
- BFS now collects forward edges in `all_edges` whenever liveness checking is enabled, not only when DOT export is requested. This adds memory proportional to total transitions (one `(usize, Option<Arc<str>>)` per edge) during the BFS phase, in exchange for skipping the duplicate `next_states` pass during liveness. Specs that are state-count-bounded but memory-tight may need to budget for the extra edge storage
- `tla-mcp` binary is shipped as source in this release (`cargo install --bin tla-mcp`); pre-built binaries for the MCP server are not yet produced by the release pipeline

## [0.3.11] - 2026-05-02

### Fixed

- Parser auto-detection for `Init` / `Next` / invariant names no longer misclassifies parameterized helpers. Operators like `InvokeAction(p)`, `InitNode(k)`, or `NextStep(n)` were being treated as the spec's Init/Next or as invariants and evaluated with their parameters unbound, causing `undefined variable` errors at state 0. Fix gates all three classifications on `params.is_none()` (#35)

### Added

- `test_cases/should_pass/FRList.tla` — Fomitchev–Ruppert lock-free linked list, structural correctness (paper Inv 1–5 plus three derived invariants), with auto-loaded `FRList.cfg` and oracle test
- `test_cases/should_pass/FRListLin.tla` — adds a per-process operation layer with an abstract dictionary, checks the refinement invariant `dict = RegularKeys` plus per-op response validity, with auto-loaded `FRListLin.cfg` and oracle test
- `test_cases/should_pass/parameterized_inv_prefix.tla` — regression test locking in the auto-detection fix

## [0.3.10] - 2026-04-19

### Fixed

- `~` (negation) operator precedence: `~state \in S` now correctly parses as `~(state \in S)` instead of `(~state) \in S` (#33)

## [0.3.9] - 2026-04-08

### Added

- CI jobs `clippy-wasm`, `test-wasm`, and `build-wasm32` exercising the `wasm` feature on host and the real `wasm32-unknown-unknown` target
- Host-runnable tests covering every `CheckResult` and `PrepareSpecError` variant exposed through the wasm bindings

### Changed

- Internal consolidation of `src/wasm.rs`: all four `wasm_bindgen` entry points now flow through a single `check_internal` helper, with shared `WasmCheckResult` constructors for the `CheckResult → JSON` mapping (no public API change)
- `prepare_spec` and `CheckerConfig::spec_path` are now compiled on `wasm32-unknown-unknown`, fixing the previously broken target build

## [0.3.8] - 2026-04-07

### Fixed

- Variant names in wasm.rs (`CheckResult` arm names matched against wrong string literals)
- Clippy `missing_const_for_thread_local` warning on `RNG` thread-local

## [0.3.7] - 2026-04-03

### Fixed

- `..` (range) operator not recognized in recursive function domains (`f[i \in 1..N]`) and CHOOSE domains (`CHOOSE x \in 1..N : P`)
- INSTANCE/EXTENDS resolution in interactive mode
- Finding initial states through static instance references (e.g., `Init == MyInstance!Init /\ ...`)

### Added

- Practical TLA+ user guide with paired specs for writing actions patterns

## [0.3.6] - 2026-03-23

### Fixed

- IF expressions with bulleted conjunction lists as conditions (`IF /\ cond1 /\ cond2 THEN`)
- IF conditions with multi-line inline conjunctions where `/\` is outdented relative to the first operand
- Leading `/\` in IF THEN/ELSE branches (e.g., `THEN /\ expr1 /\ expr2`)
- Nested EXCEPT updates through records inside functions (`[f EXCEPT ![key].field = val]`)

## [0.3.5] - 2026-03-22

### Fixed

- `contains_prime_ref` infinite recursion when analyzing `RECURSIVE` operator bodies, causing the checker to hang on any spec using recursive operators inside Next actions

## [0.3.4] - 2026-03-08

### Fixed

- `SPECIFICATION` cfg directive extracting only the first init conjunct, producing 0 initial states for multi-variable specs

## [0.3.3] - 2026-02-25

### Added

- WASM build pipeline with clean, `package.json` generation, and npm packaging
- `wasm-publish` task for npm publishing

### Fixed

- Inline `\/` operators within bulleted disjunction lists (e.g., `\/ A \/ B \/ C` on one line)
- `SPECIFICATION` cfg directive failing to find definitions ending with `Spec`
- Nested bulleted `\/` lists inside parentheses now use `parse_and_item` for correct inline handling

## [0.3.2] - 2026-02-16

### Fixed

- `(unnamed)` action labels in counterexample traces

### Added

- `counterexample_actions_alignment` test case
- `.cfg` files for specs that need constants

## [0.3.1] - 2026-02-14

### Added

- `--dot-mode` flag with four DOT export modes: `clean` (default), `full`, `trace`, `choices`
- `DotExport` context struct for cleaner `export_dot` API
- WASM `dot_mode` option in `check_spec_with_options`

### Changed

- Default DOT export changed from full (all edges) to clean (no self-loops, parallel edges merged)
- `export_dot` now takes a `DotExport` struct instead of individual parameters

## [0.3.0] - 2026-02-13

### Added

- TLC-compatible `.cfg` file parser with auto-discovery (`Spec.cfg` next to `Spec.tla`)
- Supported directives: INIT, NEXT, SPECIFICATION, CONSTANT(S), INVARIANT(S), PROPERTY/PROPERTIES, SYMMETRY, CHECK_DEADLOCK
- WASM `check_spec_with_options` API with unified options object
- WASM `check_spec_with_cfg` API for cfg file support
- WASM unit tests
- Bench profile (`panic = "unwind"`, `strip = false`)

### Changed

- Batch candidate inference across all variables in a single AST walk
- Replaced `Env` BTreeMap with Vec-backed struct (~15% speedup on model checking)
- Extracted `substitution.rs` from `modules.rs` for expression substitution logic
- Gated `ratatui`/`crossterm` dependencies for non-WASM targets only
- `CheckResult::NextError` and `InvariantError` now carry DOT graph data
- `do_export` refactored to return `Option<String>` for WASM compatibility

### Fixed

- WASM constant/cfg precedence: JSON constants now correctly override cfg constants
- WASM `allow_deadlock` flag now properly propagated to `apply_config`
- `substitute_expr` now recurses into TLC builtins and Bag operations
- `Env::remove` preserves insertion order (changed from `swap_remove` to `remove`)
- `split_top_level` handles escaped quotes and brace depth correctly

## [0.2.0] - 2026-02-05

### Added

- Parameterized INSTANCE declarations (`Alias(p) == INSTANCE M WITH ...`)
- Qualified calls to instance operators (`Alias!Op(args)`, `Alias(v)!Op(args)`)
- Library module support (modules without Init/Next can be used as INSTANCE targets)
- Stdlib modules (Naturals, Sequences, TLC, etc.) work with `LOCAL INSTANCE`
- `UNCHANGED<<vars>>` now expands tuple-valued definitions (e.g., `vars == <<x, y>>`)

## [0.1.1] - 2026-02-05

### Fixed

- Eliminated all production `unwrap`/`expect`/`panic` calls in checker, SCC, interactive mode, module registry, and renderer
- Fixed O(N^4) next-state enumeration for specs with top-level `\E` (existential quantifier) — mutex.tla with 78 processes went from ~2 minutes to under 1 second

### Changed

- `next_states_impl` now resolves zero-argument definition references before dispatching to `expand_and_enumerate` or `enumerate_next`

## [0.1.0] - 2026-02-04

Initial public release.

### Features

- Full TLA+ model checker with BFS state exploration
- Recursive descent parser for TLA+ specifications
- Interactive TUI mode (`--interactive`) with state exploration, expand/collapse for grouped changes
- Counterexample replay mode (`--replay`)
- Symmetry reduction (`--symmetry`)
- Liveness checking with fairness constraints and SCC algorithm (`--check-liveness`)
- Scenario exploration (`--scenario`)
- Parameter sweeps (`--sweep`)
- Property counting with depth-stratified breakdowns (`--count-satisfying`)
- Continue past violations to collect all counterexamples (`--continue`)
- DOT graph export (`--export-dot`)
- JSON output (`--json`)
- Counterexample trace export (`--trace-json`, `--save-counterexample`)
- WASM target support

### Standard Library Modules

- Naturals, Integers, Reals
- Sequences (including `SortSeq`, `SelectSeq`, `Permutations`)
- FiniteSets
- Bags
- Bits (bitwise operators)
- TLC (PrintT, ToString, RandomElement, TLCGet, TLCSet, Assert)

### Performance

- Vec-based state representation (replacing BTreeMap)
- Env caching and primed variable name caching in BFS loop
- Disjunct decomposition for next-state evaluation
- Release profile with LTO, single codegen unit, and symbol stripping (1.3M binary)
