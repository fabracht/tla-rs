# TLC conformance

tla-rs is checked against TLC mechanically: every conformance case carries the outcome a
real TLC run produced, and a test fails when tla-rs stops agreeing with it. The gate shows
where the two differ. Whether tla-rs should change is decided by the rule in
"When tla-rs and TLC differ".

## Authority

1. TLC with `-workers 1` gives the recorded result every case is compared with.
2. Where tla-rs differs from TLC on purpose (sound liveness under `SYMMETRY`, running
   without `INIT`/`NEXT` in the cfg), the case stays in the expected failures with that
   reason. It is never deleted to make the count look better.
3. A recorded TLC answer counts only once a local TLC has reproduced it
   (`scripts/conformance-oracle.sh`). Cases it did not reproduce are listed in the
   corpus's `unconfirmed.txt` and are not run.

## When tla-rs and TLC differ

Decide what the right behaviour is before changing tla-rs to match TLC. Take the first case
that applies:

1. **The evaluation reaches a value TLA+ does not specify** (a function applied outside its
   domain, `1 \div 0`, an integer compared with a string): follow TLC's error, because it
   usually exposes a mistake in the spec. This holds even if the whole formula is true
   whatever that value is, such as `(1 \div 0 = 1) \/ TRUE`. If TLC raises no error, tla-rs
   raises none either: `/\`, `\/`, `=>` and `IF` are evaluated from left to right, and an
   expression that is never needed raises no error. In the initial predicate and the
   next-state action TLC can also explore the disjuncts after a true one, so check those
   with a TLC run. `EXCEPT` with a key outside the domain is specified and returns the
   function unchanged, but a key that cannot be compared with the domain's elements is an
   error. Where only the order in which a set is visited decides whether the error is
   reached, case 3 applies, whether or not TLC raises it.
2. **TLA+ or its grammar settles it:** give that answer, whether or not TLC does. This
   includes an operator that TLC implements in Java but a module defines in TLA+, and
   whether a spec satisfies a property: `SYMMETRY`, which only reduces the search, must not
   change that. (`CONSTRAINT` limits the behaviours checked on purpose, so it is case 4.) An
   answer computed from part of an infinite set does not count: if tla-rs cannot compute the
   right answer, it reports an error too.
3. **TLA+ allows several results, or the result depends on how TLC stores or orders values**
   (which element `CHOOSE` picks, the order a fold visits a set, whether a set was written
   `0..2` or `{0, 1, 2}`): do not copy TLC's choice. Equal values must give equal results
   (#659).
4. **It exists only in TLC** (the cfg file and its options, `TLCGet`, `POSTCONDITION`, exit
   codes): follow TLC's documentation, and its behaviour where the documentation says
   nothing. A tla-rs extension, such as running without `INIT`/`NEXT`, is kept only by the
   maintainer's decision.

Apart from such an extension, a difference is kept under case 2 or 3, or under case 4 where
TLC contradicts its own documentation, and only once steps 1 to 3 of "Disputing TLC" have
proven it.

A fix that moves tla-rs toward TLC says which case applies. If the cases do not decide it,
the maintainer does. A difference that is kept stays in the expected failures, in a group
whose name ends in "(documented difference)", and its reason cites the evidence.

## Disputing TLC

When a difference may be kept, TLC may also have a bug worth reporting. Report it only
after the correct behaviour is proven, in this order:

1. **Reproduce it.** Reduce it to a minimal spec and run it on the TLC version that
   confirmed the records and on the latest TLC release. Keep the spec, the cfg, the command
   and both outputs. If the latest release agrees with tla-rs, there is nothing to report:
   say so in the entry's reason.
2. **Prove what is right.** Cite the definition that settles it: *Specifying Systems*, the
   TLA+ grammar or the standard module. Where it can be tested, add a spec that shows the
   contradiction, such as two values TLC finds equal and then treats differently. An
   argument from what tla-rs does is not proof.
3. **Try to refute it.** Someone who did not find it checks the proof against the source.
   Where no test can show what is right, three independent reviewers judge it from the
   spec and the source, without being told the conclusion, and the majority decides.
4. **Search for it** in the tlaplus/tlaplus issues, open and closed, and read the
   discussion. If it is there, link that issue instead of writing a new one. An open issue
   is not proof: its maintainers may not agree on what is right. For example, they
   disagree in tlaplus/tlaplus#1104 on whether text outside a module can hold a comment.
5. **Draft the report** with the spec, both outputs, the definition and the TLC version.
   Agents stop here: the maintainer decides and files it.

A documented limit of TLC, such as a set it cannot enumerate or an integer over 32 bits, is
not a bug: keep the right answer, cite the limit, and report nothing.

If step 1, 2 or 3 fails, the difference is unproven. It stays listed as a failure to work,
not as a documented difference, and nothing is reported.

If a public comparison of checkers, such as soasme/tlaplus-arena, counts a proven
difference against tla-rs, the same evidence goes there as a dispute, also filed by the
maintainer.

## What is compared

| TLC result | Compared |
|---|---|
| exit 0 | pass, and the number of distinct states |
| exit 10 | assumption violation |
| exit 11 | deadlock |
| exit 12 or 13 | property violation (invariant, action, initial-state or temporal) |
| any other exit | error (the class of the error is not compared) |

Not compared yet: the name of the violated property, the search depth and the length of
the counterexample.

## Corpora

| Corpus | Where | Cases | Source |
|---|---|---|---|
| `tlx` | `tests/conformance/tlx` | 429 run, 15 unconfirmed | the `tests/specs` suite of tlaplus-x/tlx at commit `722968e` (MIT, `tests/conformance/tlx/LICENSE`), with its TLC 2026.10.02 outputs |

The liveness corpus (`tests/liveness_corpus`, `tests/liveness_oracle.rs`) follows the same
rules with its own manifest.

A case is `specs/<id>.tla` with `specs/<id>.cfg` and the TLC record `specs/tlc/<id>.out`.
A `specs/<id>.flags` file holds TLC flags; only `-deadlock` is supported, and a case with
any other flag is not run.

## The gate

`cargo test --test conformance` runs the built `tla` binary on every case, four at a time,
each stopped at 60 s or 1 GiB of memory. `expected_failures.json` lists every case that
differs from TLC, with what tla-rs reports (`observed`), its cause group (`group`) and the
message (`reason`). The gate fails when:

- a case outside the list differs from TLC: a regression;
- a listed case now agrees with TLC: remove its entry in the same change;
- a listed case differs in a new way: the change moved it, so update the entry or fix it.

An entry may carry `"flaky": true` only when its outcome depends on timing or on the
memory cap (a case stopped at the cap on one machine can fail on its own on another).
`TLA_CONFORMANCE_REPORT=<file>` writes every case's expected and observed outcome and its
run time.

## Working a failure

1. Work a root cause, not a single case and not a whole `group`: a group is a symptom
   sorted by error message and can hold several unrelated causes ("state count differs"
   holds at least four).
2. Open or find the issue for the root cause, list the case ids in it, and put its number
   in the `issue` field of those entries.
3. Decide with "When tla-rs and TLC differ" whether tla-rs should change. If not, record
   the evidence in the entry's reason and stop.
4. Fix it. The fix removes the entries of the cases that now agree, and adds a regression
   test of its own under `test_cases/`.

## Documented differences

Cases in the group "depends on TLC's value order" pass in TLC only because the spec
asserts which element `CHOOSE` picks or in which order a fold visits a set. TLC orders
strings and model values by when it first created them (cfg, then module tokens, then
run-time strings in evaluation order), and the sets in a `SUBSET` by size first; tla-rs
orders them by value. TLA+ allows either pick, and reproducing TLC's order would
tie tla-rs to TLC's evaluation order. They stay listed and are not raid work.

The same order decides `CMP81Fold`'s state space: each checker folds a record's fields in
its own order, so an action guarded by such a fold is enabled in tla-rs and not in TLC,
and tla-rs finds 26 times as many distinct states before the violation. It agrees with
TLC, but its debug build takes about 20 s locally and passes the 60 s cap on some CI runs,
which run four cases at once, so its entry is `flaky` (#623).

The case in the group "TLC computes TLCExt!Trace wrong in a CONSTRAINT" passes in TLC
because, in a `CONSTRAINT`, TLC 2026.10 gives `Trace` a path of two or three states past
the second step (TLC also leaves states out in the invariants of a state outside the
`CONSTRAINT`). tla-rs gives the whole path from an initial state. TLC removed
`TLCExt!Trace` on 2026-12-12 (tlaplus/tlaplus commit 3ebc60ced), so v1.8.0 rejects the spec
and there is nothing to report.

Cases in the group "runs without INIT or NEXT in the cfg" are errors in TLC because the
cfg names no initial predicate or next-state relation; tla-rs takes the definitions named
`Init` and `Next`. That is a tla-rs feature and stays.

Cases in the group "precedence of SUBSET, UNION and DOMAIN changed in TLC 2026.12" were
recorded with TLC 2026.10. TLC 2026.12 rejects their unparenthesized operators as a
precedence conflict, and so does tla-rs when it evaluates the definition.

The groups below hold errors in TLC where TLA+ gives a value. Page numbers are those of
*Specifying Systems*. Each was reproduced on TLC 2026.10.03 and on v1.8.0 (revision
7c00e6c, 2026-12-16).

- "integer over 32 bits": TLC handles only the integers from -2^31 to 2^31 - 1, a
  documented limit (page 262). The integers of tla-rs have 64 bits.
- "(+) on a function that is not a bag": the Bags module defines `(+)` as the function that
  adds the counts of its two arguments (page 343), so `[x |-> 1] (+) [x |-> 0]` is
  `[x |-> 1]`. TLC refuses a count below 1, and does not with a copy of the definition. A
  count that is not an integer is not covered: adding it has no specified value, so it is an
  error in both.
- "EXCEPT with a model value on an interval": TLC takes a model value to be different from
  every number (page 231), so it is outside the domain `0..2`, and
  `[f EXCEPT ![m] = 1]` is `f` (page 302). TLC gives `f` when the domain is written
  `{0, 1, 2}` and reports an error when it is written `0..2`, although it finds the two
  functions equal, so a run can depend on which of them it stored first. It does the same for
  a tuple and a record, equal to functions on `{1, 2}` and `{"a"}`, and for any key of
  `<<>>`, whose domain is empty: `[<<>> EXCEPT !.a = 1]` is `<<>>` here and an error in TLC,
  which gives `<<>>` for `[[n \in {} |-> n] EXCEPT !.a = 1]`.
- "literal body of an operator argument": `BagOfAll(LAMBDA x : 2, EmptyBag)` is `EmptyBag`
  by the module's definition. TLC hands an operator whose body is a numeral or a string to
  its Java code as a value, and then reports that it is not an operator; `LAMBDA x : 1 + 1`
  works.
- "tuple binder over a function equal to a tuple": `[k \in {1, 2} |-> 0]` and `<<0, 0>>` are
  the same value (page 306), in TLC too, but TLC refuses the first in
  `\E <<p, q>> \in S : P`, which is defined by `<<p, q>> \in S` (page 294).
- "fairness of an action that leaves a variable free": `ENABLED <<A>>_v` asks whether some
  next state exists (pages 312-313), so `WF_v(A)` has a meaning when `A` does not mention
  the primed value of a variable in `v`. TLC needs that value to evaluate `v` in the next
  state, and reports an error for a primed variable that has none (pages 238 and 240). For
  the fairness of the `SPECIFICATION`, tla-rs reads enabledness from the steps in the state
  graph, and reports the same error as TLC in a state where they do not settle it. In a
  `PROPERTY` it always reports TLC's error.
- "temporal formula TLC calls a tautology": a property that every behavior satisfies is
  satisfied, and one that holds trivially does not hide the violation of another. TLC
  refuses it only when its simplification happens to reduce the negation to `FALSE`:
  `<>[]TRUE => TRUE` is refused and `<>[]TRUE` passes.
- "temporal formula too large for TLC's normal form": TLC expands the fairness conditions
  and the negated property into a disjunctive normal form and stops when it is too large
  (tlaplus/tlaplus#1251).
- "constant invariant equal to FALSE": the invariant is violated in the first initial state.
  TLC reports at startup that it is equal to `FALSE`, and a violation for the equivalent
  `1 > 2 /\ x = x`. Both answers tell the user the same thing.
- "property of a specification without behaviors": when no state satisfies `Init`, every
  property holds (section 8.1). TLC evaluates some constants before it looks for initial
  states, and reports an invariant or property that is `FALSE`, a constant it cannot
  evaluate under `<>` and a next-state relation that is a constant. tla-rs warns that no state satisfies `Init`.
- "liveness under a VIEW": a `VIEW` says which states the search keeps, not what a property
  means, so tla-rs checks liveness on all the states as long as they fit its budget. TLC
  checks it on the states kept, and can report a violation that does not exist (page 244).
  It can also miss one: when the `VIEW` and a `CONSTRAINT` read `TLCGet("level")`, the steps
  of a cycle lead to new entries until the constraint ends them, so TLC finds no cycle.
  Fixture: `tests/view_values.rs` (#756).

These kept differences have no corpus case:

- The sets built from `Nat` and `Int` have one value, so `Nat \subseteq Int` is TRUE and
  `Nat = 0..100` is FALSE. TLC cannot enumerate an infinite set, a documented limit, and
  reports an error. Where tla-rs cannot compute the answer either, as for
  `{n \in Nat : n < 5} = 0..4`, it reports an error too, and always when a quantifier,
  `CHOOSE` or an assignment needs their elements (#430). The cases are the unit tests of
  `src/eval/infinite_sets.rs` and `tests/infinite_sets/expressions.txt`, which records
  TLC's outcome beside each verdict.
- `x + 1 = x'` assigns `x'`, as `x' = x + 1` does, and `0 = x` in the initial predicate
  assigns `x`: equality is symmetric. TLC assigns only a variable on the left (page 238) and
  reports an unassigned variable. Fixture:
  `test_cases/should_pass/equality_assigns_right_prime.tla`.
- `(x = 1)'` assigns `x'`, as `x' = 1` does: a primed expression is the expression with all
  its variables primed (page 26), so the two are the same formula. TLC does not see an
  assignment in it and reports an unassigned variable. Fixture:
  `test_cases/should_pass/primed_equality_assigns.tla` (#583).
- `f'[1] = 0 /\ f' = f` has the next states of `f' = f /\ f'[1] = 0`, because a conjunction
  does not depend on the order of its conjuncts. TLC evaluates them from left to right and
  reports a primed variable that is read before it is assigned, a documented limit (pages
  238-239). Both engines do this for an equality of a part of the variable, or
  its membership in a set that can be enumerated. Where no conjunct gives `f'` its value,
  `f'[1] = 0` is an error as in TLC (#356); any other early read, such as `x' > 0 /\ x' = 1`, is still an error, a limit
  that tla-rs shares. Fixture:
  `test_cases/should_pass/prime_read_before_assigned.tla` (#549).
- `(x >= 0 \/ 1 \div 0 = 1) /\ x' = x + 1` in the next-state action does not evaluate the
  division: a conjunct without primed variables has a value, and its first true disjunct (or
  the first witness of an `\E`) decides it. While a primed variable is still unassigned, TLC
  takes each disjunct as a separate way to a next state and evaluates them all, so it reports
  the error. Read literally, case 1 above would follow it; the maintainer decided otherwise,
  because the states found are the same: only an error in the skipped disjunct is missed,
  and with `TLA_ENGINE=inference` a side effect such as `TLCSet` too, which the default
  engine runs. Fixture: `test_cases/should_pass/decided_conjunct_skips_disjunct.tla` (#342).
- With both `SYMMETRY` and `VIEW`, a state is left out when the view of any renaming of it
  has been found (pages 243-246). TLC takes the view of one renaming only, the least one by
  its order of the variables, which follows their names: in the fixture it finds 18
  distinct states, and 10 with the names `f` and `owner` exchanged. tla-rs finds 10 with
  either. Fixture: `test_cases/should_pass/view_symmetry_renamed.tla` (#628).
- `\E <<p, q>> \in S : P`, `\A`, `CHOOSE` and `{<<p, q>> \in S : P}` bind only the pairs in
  `S`: they are defined by `<<p, q>> \in S` (page 294) or `y = <<p, q>>` (pages 296 and 301),
  so a member that is not equal to any pair, such as `<<1, 2, 3>>`, `[k \in {2, 3} |-> 0]` or a
  model value, is passed over. In a quantifier, in `CHOOSE` and in a filter over a set such as
  `Seq(S)`, TLC reports an error for any member that is not a pair, if it reaches it before the
  result is decided. In a filter over a set it enumerates, its versions differ for a tuple of
  another length: TLC v1.8.0 (rev 7c00e6c) passes over it, and TLC 2026.10.03 (rev 1813307)
  binds the first elements of a longer one and stops at a shorter one with "Index 1 out of
  bounds for length 1". So with `S == {<<1>>, <<4, 5>>}`,
  `{<<p, q>> \in S : p = 4} = {<<4, 5>>}` passes in the first only, and
  `\E <<p, q>> \in S : p = 4` is an error in both. When another bound of the expression is
  empty there is nothing to bind, and no member is tested, as in TLC. Whether a number, a set or a record with two
  fields equals a pair is not specified, and a string is a tuple of characters (page 307)
  whose values neither checker has, so both report an error.
  `{e : <<p, q>> \in S}` and `[<<p, q>> \in S |-> e]` are defined over every member of `S`
  (pages 301 and 304), and one that is not a pair leaves `p` and `q` unspecified: both report
  an error there too, also when `e` does not use them, the function only at that point. Fixture:
  `test_cases/should_pass/tuple_pattern_length.tla`.
- Two functions, records or tuples that differ in a part of comparable kinds are unequal,
  whatever the other parts are (page 303), and so are two sets when one has a member that
  differs in this way from every member of the other, because equal sets have the same
  members. TLC visits the parts in its order and
  reports an error when it reaches a part it cannot compare first: writing the fields of a
  record in another order changes its answer. Fixtures:
  `test_cases/should_pass/equality_kinds_missed_tuple_order.tla` and
  `equality_kinds_missed_model_value_order.tla`. Where no such difference settles it, as in
  `{1, "a"} = {1}` or a membership test that misses with a member it cannot compare, both
  report an error in any order. The answer then depends on an equality TLA+ does not specify,
  such as `1 = "a"`, except where several comparisons are FALSE only taken together. Both
  look at each alone, so `{1, 2} \subseteq {"a"}` and `<<1, 2>> = <<"a", "a">>` are errors in
  both, although 1 and 2 cannot both equal `"a"` and each is FALSE whatever `1 = "a"` is.
- `DOMAIN [n \in S |-> e]` and `DOMAIN f` of a function definition are `S`, also when `e`
  fails for some `n`: that is the definition of the function constructor, whatever `e` is.
  TLC agrees for a recursive function definition and where it keeps `S` unlisted (a
  `SUBSET`, a product, a function or record set, `Nat`). Over other sets it builds the
  function first and reports the error of the value, so which functions raise it is a
  matter of how TLC stores them. Read literally, case 1 above would follow TLC's error;
  the maintainer decided otherwise, because `DOMAIN` does not need the values (#660).
  The same holds for a member that a tuple of bound names does not match:
  `DOMAIN [<<p, q>> \in {5} |-> 0]` is `{5}`.
  Where the function comes from another expression, such as an `IF`, an `EXCEPT` or a
  definition reached through a named instance (`DOMAIN I!f`), tla-rs builds it and
  reports the error too. Fixtures: `test_cases/should_pass/domain_without_values`.
- In a module `M` instanced with `r <- 0`, `LET J == INSTANCE N WITH w <- r IN ENABLED J!A`
  asks whether some next value of `M`'s own variable `r` makes `J!A` true. The meaning of the
  `LET` is that of its body in `M`, with the definitions the `INSTANCE` makes there (section
  17.4, page 326), so `J!A` is `N`'s `A` with `r` for `w`. The instance of `M` then replaces
  the primed variables under `ENABLED` by new names before it substitutes `0` for `r`
  (section 17.8, pages 335-338). TLC gives that answer when `J` is declared outside the
  `LET`, when another `ENABLED` surrounds the `LET`, and for this same formula as a
  `PROPERTY`, checked in the initial states; under `INVARIANT` or `[]` it substitutes `0` for
  `r` first and finds `0' = 0 + 1` never enabled. An invariant that says the two ways of
  declaring `J` agree passes when TLC checks `M` and is violated when it checks an instance
  of `M`, while an instance keeps every valid formula valid (page 334). Fixtures:
  `test_cases/should_pass/instance_enabled/EnabledLetInstanceOutside.tla` (`INVARIANT`) and
  `test_cases/should_pass/instance_let_enabled/LetEnabledProperty.tla` (`PROPERTY`) (#641).
- A nested module that only a `LET N == INSTANCE Inner` names is instanced as any other: a
  nested module can be used in an `INSTANCE` later in its enclosing module (section 17.5.7,
  page 332), and the one of a `LET` is evaluated in the current context (page 326). TLC
  also reads the nested module as if it were in a file of its own, and then reports it as
  "Multiply-defined module". An unused `K == INSTANCE Inner` outside the `LET` makes TLC
  accept the same spec. Fixture:
  `test_cases/should_pass/nested_modules/NestedLetOnly.tla`.
- A `LOCAL` definition is private to its module also when a `RECURSIVE` declares its name
  first: a module that extends or instances `M` does not obtain a definition `M` declares
  `LOCAL` (pages 171 and 329). TLC v1.8.0 agrees without the `RECURSIVE`, and exports the
  definition with it: with `RECURSIVE Fact(_)` and
  `LOCAL Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)` in `M`, a module that extends `M`
  gets 24 for `Fact(4)`, and its own `Fact(n) == 7` is "Multiply-defined". tla-rs reports
  `Fact` as unknown in the first and uses the module's own in the second. The community
  modules `Json` and `Bitwise` write such definitions, and no spec of the TLA+ Examples uses
  one of them outside its module. Test: `a_local_recursive_definition_is_private` in
  `tests/local_definitions.rs`.
- `@` is the old value of the `EXCEPT` it is written in: in `[f EXCEPT ![c] = e]` the
  expression `e` can contain `@`, where it means `f[c]` (page 49), and SANY ties each `@`
  to that `EXCEPT`. TLC takes the innermost `EXCEPT` it is evaluating instead when the `@`
  is in a `LET` operator with parameters, in a `LAMBDA`, or in the `WITH` of a `LET`
  instance or an argument of its operators:
  `[<<5>> EXCEPT ![1] = LET h(e) == @ + e IN [<<70>> EXCEPT ![1] = h(1)][1]]` is `<<71>>` in
  TLC and `<<6>>` in tla-rs. With the function `h[e \in 1..2] == @ + e` in place of the
  operator, TLC gives `<<6>>` too. Test:
  `an_old_value_belongs_to_the_update_it_is_written_in` in `tests/readings.rs` (#682).

## Adding a corpus

1. Put the specs, cfgs and TLC outputs under `tests/conformance/<name>/specs`, with the
   source's license.
2. Run `scripts/conformance-oracle.sh <name>` with a local TLC; move what it does not
   reproduce to `unconfirmed.txt`.
3. Run the gate with `TLA_CONFORMANCE_REPORT` and write `expected_failures.json` from it.
4. Add a `#[test]` for the corpus in `tests/conformance.rs` and a row to the table above.

Candidates, in order: the FuzzTLA stock preset, tlaplus/Examples, TLC's own regression
suite.
