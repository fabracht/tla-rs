# TLA+ Syntax Coverage Status

Cross-checked against:
- [tree-sitter-tlaplus grammar](https://github.com/tlaplus-community/tree-sitter-tlaplus)
- [vscode-tlaplus TextMate grammar](https://github.com/tlaplus/vscode-tlaplus)
- [Specifying Systems by Leslie Lamport](https://lamport.azurewebsites.net/tla/book-02-08-08.pdf)

---

## Fully Implemented ✓

### Logical Operators
| ASCII | Unicode | Description |
|-------|---------|-------------|
| `/\` | ∧ | Conjunction (AND) |
| `\/` | ∨ | Disjunction (OR) |
| `~` | ¬ | Negation (NOT) |
| `=>` | ⇒ | Implication |
| `<=>`, `\equiv` | ≡ | Equivalence |
| `\land` | | Conjunction (alias), infix only |
| `\lor` | | Disjunction (alias), infix only |
| `\lnot`, `\neg` | | Negation (aliases) |
| `TRUE`, `FALSE` | | Boolean constants |

### Comparison Operators
| ASCII | Unicode | Description |
|-------|---------|-------------|
| `=` | | Equality; comparing values TLC cannot compare (an integer, string, boolean, set or function with a value of another kind, other than an untyped model value; a typed model value such as `p_1` with a value that is no model value, or with one of another type) is TLC's error, also inside `#`, `\in` and `\notin` |
| `/=`, `#` | ≠ | Inequality |
| `<` | | Less than |
| `>` | | Greater than |
| `<=`, `=<`, `\leq` | ≤ | Less than or equal |
| `>=`, `\geq` | ≥ | Greater than or equal |

### Arithmetic Operators
| ASCII | Unicode | Description |
|-------|---------|-------------|
| `+` | | Addition |
| `-` | | Subtraction / Negation |
| `*` | | Multiplication |
| `/` | | Integer division (aliased to `\div`; warns once — in TLA+ `/` is real division from the Reals module; use `\div`). In a spec that extends `Reals` or `RealTime`, `/` is the Reals definition, which fails as in TLC. A module may define `/` itself; in a spec that defines `/` anywhere, a use that no definition reaches (before it, outside its `LET` or nested module, or in any module loaded through `EXTENDS` or `INSTANCE` while another defines `/`) is a parse error, as in SANY, and a root that both extends `Reals` and defines `/` uses its own definition, where SANY rejects the redefinition |
| `\div` | | Integer division |
| `%` | | Modulo; the divisor must be positive, as in TLC (`(-7) % 2 = 1`; `7 % 0` and `7 % (-2)` are errors) |
| `^` | | Exponentiation |
| `..` | | Integer range |
| `\b` | | Binary literals (`\b1010` = 10) |
| `\o` | | Octal literals (`\o17` = 15) |
| `\h` | | Hexadecimal literals (`\hFF` = 255) |

### Set Operators
| ASCII | Unicode | Description |
|-------|---------|-------------|
| `\in` | ∈ | Membership |
| `\notin` | ∉ | Non-membership |
| `\subseteq` | ⊆ | Subset or equal |
| `\subset`, `\supseteq`, `\supset` | ⊂, ⊇, ⊃ | No meaning of their own, as in TLA+: a spec defines them (`A \subset B == A \subseteq B /\ A # B`) or their use is an error |
| `\union`, `\cup` | ∪ | Union |
| `\intersect`, `\cap` | ∩ | Intersection |
| `\` | | Set difference |
| `\times`, `\X` | × | Cartesian product; `A \X B \X C` is a set of triples, and a parenthesized product is one component: `(A \X B) \X C` is a set of pairs whose first element is a pair |
| `SUBSET` | | Powerset. Its elements are listed for a set of at most 20 elements by default (`--max-powerset`); membership, inclusion, `Cardinality` and `IsFiniteSet` work above that |
| `UNION` | | Distributed union |
| `{x \in S : P}` | | Set filter |
| `{e : x \in S}` | | Set map; `{(x \in S) : y \in T}`, with parentheses, maps the membership test, where `{x \in S : P}` is a filter |
| `{<<x, y>> \in S : P}` | | Set filter with tuple binder |
| `{e : <<x, y>> \in S}` | | Set map with tuple binder |
| `{e : x, y \in S, z \in T}` | | Set map with several names per bound, each ranging over its set; a name bound twice, or a tuple binder sharing its `\in` with other names, is an error, as in SANY |
| `Cardinality(S)` | | Set cardinality (FiniteSets) |
| `IsFiniteSet(S)` | | Finiteness test (FiniteSets): FALSE for `Nat`, `Int`, `STRING`, an infinite union, intersection or difference of them such as `Nat \ {0}`, and for `Seq(S)`, `SUBSET S`, `S \X T`, `[a : S]` or `[S -> T]` when its parts show it is infinite (`Seq({1})`, `SUBSET Nat`); TRUE when its parts show it is finite, however large it is (`[1..30 -> 1..30]`, `SUBSET (1..70)`, `[Nat -> {5}]`, `Nat \X {}`, `Seq({})`); an error for a set that only its elements could tell, such as `{n \in Nat : P}` |
| `BOOLEAN` | | The set `{FALSE, TRUE}` |
| `STRING` | | The set of all strings: membership only (`s \in STRING`); enumerating it is an error, as in TLC |
| `"a\"b"` | | String literal; `\"`, `\\`, `\n`, `\t`, `\r` and `\f` are escapes, any other escape is an error |

A `/\` or `\/` (or `∧`, `∨`) where an expression starts opens a junction list, and lists nest by the columns of their bullets as in SANY, inside brackets as outside them. The next bullet of the same kind at the same column starts the next item; any other operator at or left of the bullet ends the list and applies to all of it (`/\ a`, `/\ b`, then `=> c` at the bullet's column is `(a /\ b) => c`). `\land` and `\lor` are never bullets: they cannot start a list, and at the bullets' column they apply to all of it. Everything in an item, also the `)` or `THEN` of a construct opened in it, must be right of its bullet, also the `!` of `I!Op`. A tab advances to the next multiple of 8.

### Operator Precedence
The infix operators that bind tighter than the relations (`@@` through `^`), built-in or user-defined, and the prefix `-`, `SUBSET`, `UNION` and `DOMAIN` nest by the precedence ranges of SANY's operator table (tla2tools' `tla2sany.parser.Operators`); the relations, the junctions, `=>`, `<=>`, `~>`, `~`, `\cdot` and the temporal operators (`ENABLED`, `[]`, `<>`) are parsed on their own levels. `..` binds tighter than `\cup`, `\cap` and `\`, so `1..2 \cup 4..5` is `(1..2) \cup (4..5)` and `1..Len(s) \ S` is `(1..Len(s)) \ S`; `\X` binds tighter than `\cup` (`A \cup B \X C` is `A \cup (B \X C)`); `*` binds tighter than `%` (`7 % 2 * 3` is `7 % 6`); `(-)` binds tighter than `(+)`; a prefix `-`, `SUBSET`, `UNION` or `DOMAIN` takes only the operators that bind tighter than it (`-a * b` is `-(a * b)`, `SUBSET a ^^ b` is `SUBSET (a ^^ b)`). `SUBSET` and `UNION` have the range 8-8 and `DOMAIN` 9-9, as in SANY since tlaplus/tlaplus#892 (TLC 2026.12; TLC 2026.10 and earlier use 10-13): `SUBSET S \X T` is `SUBSET (S \X T)`, `SUBSET 1..3` is `SUBSET (1..3)`, `DOMAIN f \o g` is `DOMAIN (f \o g)`, and `SUBSET a \cup b`, `UNION a \ b` and `DOMAIN a .. b` are precedence conflicts; write `(SUBSET a) \cup b`. A bound's set in `\A`, `\E`, `CHOOSE` and set and function constructors takes every operator above the relations (`\A x \in 1..2 \cup 4..5 : P`). Operators whose ranges overlap, and a non-associative operator repeated, are a parse error that asks for parentheses, as in SANY: `1..2..3`, `a \cup b \cap c`, `a \ b \ c`, `a % b + c`, `2 ^ 3 ^ 2`, `-a \X b`, `SUBSET a \cup b`.

### Quantifiers
| ASCII | Unicode | Description |
|-------|---------|-------------|
| `\A x \in S : P` | ∀ | Universal |
| `\E x \in S : P` | ∃ | Existential |
| `\A x, y \in S : P` | | Multiple variables sharing a domain |
| `\E x \in S, y \in T : P` | | Multiple independent bindings |
| `\E <<x, y>> \in S : P` | | Tuple-binding destructuring (also `\A`, set comprehensions, `CHOOSE`, fn def) |
| `CHOOSE x \in S : P` | | Bounded Hilbert choice |
| `CHOOSE x : x \notin S` | | Unbounded: an error, as in TLC; replace the definition with a model value in the cfg (`CONSTANT NoVal = NoVal`, or `NoVal = [M] NoVal` for the definition in a module `M` the spec instances) |
| `CHOOSE x : x = e` | | Unbounded: an error, as in TLC; bound it (`CHOOSE x \in S : x = e`) |
| `\A x, y : P`, `\E x : P` | | Unbounded: parsed, and an error when evaluated, as in TLC ("attempted to evaluate the unbounded \A x"), so a module that states one in an unused definition, a `THEOREM` or an instanced module's `ASSUME` loads; a root `ASSUME` is evaluated, as in TLC. Bound and unbounded names do not mix (`\A x \in S, y : P`), as in SANY |
| `\AA x : F`, `\EE x : F` | | Temporal quantifiers: parsed, and an error when evaluated or checked as a property, as in TLC |

### Function Operators
| ASCII | Unicode | Description |
|-------|---------|-------------|
| `[x \in S \|-> e]` | | Function definition |
| `[<<x, y>> \in S \|-> e]` | | Function definition with tuple binder |
| `[x \in S, y \in T \|-> e]`, `[x, y \in S \|-> e]` | | Function of several bound variables, with domain `S \X T` (`S \X S`) |
| `f[x \in S] == e`, `f[x \in S, y \in T] == e` | | Function definition at the top level or in a `LET`, recursion included; applying it evaluates only the points it needs, so `f[n \in Nat]` works |
| `f[x]` | | Function application |
| `f[a, b]` | | Application to several arguments, `f[<<a, b>>]`; `[f EXCEPT ![a, b] = e]` likewise |
| `DOMAIN f` | | Function domain. `DOMAIN` of a function constructor or definition is the set after its `\in`, and the values are not evaluated, so an error in one of them is not raised (`DOMAIN [y \in {0} \|-> <<1>>[5]]` is `{0}`), where TLC raises it over most finite sets (#660). Of any other expression, such as an `IF`, an `EXCEPT`, an operator applied to arguments or a definition of a named instance (`DOMAIN I!f`), the function is built first, and its errors are raised |
| `[f EXCEPT ![a] = b]` | | Function update; `f` itself when `a` is outside `DOMAIN f`, and `b` is not evaluated then |
| `@` | | The old value in the `EXCEPT` it is written in, also in a `LET` definition or a `LAMBDA` that another `EXCEPT` applies: `[<<5>> EXCEPT ![1] = LET h(e) == @ + e IN [<<70>> EXCEPT ![1] = h(1)][1]]` is `<<6>>`, where TLC gives `<<71>>` |
| `[S -> T]` | | Function set |
| `@@` | | Function merge |
| `:>` | | Single function constructor |
| `\|->` | ↦ | Maps-to |
| `->` | → | Arrow (in function sets) |
| `LAMBDA x : e` | | Anonymous function |

### Sequence Operators
| ASCII | Description |
|-------|-------------|
| `<<a, b, c>>` | Tuple/sequence literal |
| `s[i]` | Element access |
| `Len(s)` | Length |
| `Head(s)` | First element |
| `Tail(s)` | All but first |
| `Append(s, e)` | Append element |
| `\o`, `\circ` | Concatenation (disambiguated from octal by context); `\circ` is the same operator, so a definition of either defines both |
| `SubSeq(s, m, n)` | Subsequence |
| `SelectSeq(s, Test)` | Filter sequence by predicate (`Test` a `LAMBDA`, operator name, operator parameter, `LET` operator or instance operator) |
| `Seq(S)` | Set of all sequences (membership tests only, not enumerable) |

As in TLC, `Len`, `\o`, `SubSeq` and `Tail` also accept a string, whose elements are UTF-16 code units: `Len("abc") = 3`, `"ab" \o "c" = "abc"`, `SubSeq("abcd", 2, 3) = "bc"`, `Tail("abc") = "bc"`, `Len("😀") = 2`. `Head`, `Append` and indexing (`"abc"[1]`) reject a string, as TLC does.

### Record Operators
| ASCII | Description |
|-------|-------------|
| `[a \|-> 1, b \|-> 2]` | Record literal |
| `r.field` | Field access |
| `[field1: S1, field2: S2]` | Record set |

### Control Flow
| ASCII | Description |
|-------|-------------|
| `IF P THEN e1 ELSE e2` | Conditional |
| `CASE p1 -> e1 [] p2 -> e2` | Case expression |
| `LET x == e IN body` | Local definition, also of an operator with parameters (`f(a) == e`), which can be operators (`Ap(g(_), a) == g(a)`, `F(_ \prec _) == 1 \prec 2`), or of an infix operator (`a \succ b == e`, `a ** b == e`). A definition, or an operator argument, that fails to evaluate is an error only where the body reaches it, as in TLC, wherever the expression is evaluated: an action in the search or under `WF`/`SF`, `ENABLED`, an invariant or a property |

### State Operators
| ASCII | Description |
|-------|-------------|
| `x'` | Primed variable (next state); prime distributes over expressions and defined operators, so `Op'` and `(f[i])'` prime every state variable within; bound variables and constants keep their value, a primed operator parameter primes its argument, and a primed `LET` whose name is read by a call evaluated whole in the next state, such as an instance operator call or `ENABLED`, is itself evaluated in the next state; a primed definition that stands for a state variable (through instance substitutions, nested instances and `LET` bodies), `I!Op'` or an unnamed instance's `Op'`, is that variable primed and can be assigned |
| `UNCHANGED <<x, y>>` | Variables unchanged; `UNCHANGED e` for any expression `e` of the current state is `e' = e` (`UNCHANGED Len(q)`, `UNCHANGED (a + b)`, `UNCHANGED <<x, f[i]>>`, `UNCHANGED (f)[1]`), each component of a tuple separately and in order, nested tuples flattened, also of a tuple a definition without parameters, a `LET` name or an instance substitution stands for (`UNCHANGED vars` with `vars == <<y, z>>` and `y <- f[1] + f[2]`, `UNCHANGED a` with `a <- <<x, f[1]>>`): a variable component is `v' = v`, which assigns it, and any other component, a record or function included, is `e' = e`, compared whole; an operand that unfolds through `LET` to a variable assigns it; a primed operand is rejected |

### Relation Operators
| ASCII | Unicode | Description |
|-------|---------|-------------|
| `^+` | ⁺ | Transitive closure |
| `^*` | | Reflexive-transitive closure |

### TLC Operators
| ASCII | Description |
|-------|-------------|
| `Print(val, expr)` | Debug print (outputs to stderr) |
| `PrintT(val)` | Shorthand for Print(val, TRUE) |
| `Assert(cond, msg)` | Assertion (fails if cond false) |
| `ToString(v)` | Convert value to string |
| `SystemTime` | Current time in ms since epoch (a tla-rs built-in, not defined in TLC.tla) |
| `JavaTime` | Not supported: evaluating it is an error (use `SystemTime`) |
| `Permutations(S)` | All permutations of set (max 10 elements by default; `--max-permutations`) |
| `SortSeq(s, cmp)` | Sort sequence with comparator (`LAMBDA` or any operator, as for `SelectSeq`), in TLC's insertion order; a comparator error is reported |
| `RandomElement(S)` | Random element from set (deterministic with seed). As the argument of an operator, `Go(RandomElement(S))`, it chooses once for each call, unless the argument is itself a step of the action, as `p` in `p /\ x' = 1`, which chooses there and again at the next use until every variable has its next value; a `LET` definition without parameters in `Init` or `Next` chooses at each use, all as in TLC. Unlike TLC, it still chooses at each use in a call that also has an operator argument, as an argument that names a `LET` definition, as an argument whose random choice is in a definition of another module or in a `RECURSIVE` one written later, one that is a function constructor, one that is given to a `LAMBDA`, and as the parameter of an instance ([#877](https://github.com/fabracht/tla-rs/issues/877)). A definition without parameters that uses it and reads no state has one value for the whole run, as in TLC, except in an instance with arguments or in a `LET`, in an unnamed instance when it chooses through a `RECURSIVE` or infix operator, and where the cfg replaces a constant that it uses by a definition that reads the search, such as `TLCGet("level")`. Each named instance of a module chooses for itself. A `RECURSIVE` operator without parameters chooses each time it is used. A function chooses at each point apart from the others, so that one without a value, as `Leader[{}]` of `Leader == [S \in SUBSET Procs \|-> RandomElement(S)]`, does not matter elsewhere: not where the function is applied and not in `DOMAIN Leader`, but the whole function as a value needs every point, and so does `DOMAIN I!Leader` of a named instance. A function on an infinite set, or a filter of one, that is a part of a definition and not the whole of it, such as `[a \in Nat \|-> [b \in Nat \|-> RandomElement(S)]]`, chooses again at each use |
| `TLCGet(i)` | Get the value `TLCSet` stored at index i or under a name that starts with `s:` (an error when none was stored, as in TLC), or a statistic by string key (below) |
| `TLCSet(i, v)` | Set TLC state value at index i (a nonnegative integer, or a string that starts with `s:`; any other index is an error, as in TLC; the string keys `"exit"` and `"pause"` that TLC accepts are not supported yet, #343) |
| `Any` | Special constant where `v \in Any` for all v |
| `TLCEval(v)` | Force eager evaluation (no-op in tla-rs) |

**TLCGet String Keys:** `"distinct"`, `"level"`, `"diameter"`, `"queue"`, `"duration"`, `"generated"`, `"stats"`, a record of these but `"level"`, with `initial` (the initial states generated, equal ones included) and `worker` (0), and `"config"`, a record with TLC's `mode` (`"bfs"`), `worker` (`1`) and `deadlock` (whether the run checks for deadlock); TLC's `install`, `seed` and `fingerprint` fields, which depend on its installation and run, are absent. Any other key, including `"action"` and `"spec"`, which TLC supports, fails with `TLCGet: unknown key`. `TLCGet` in a temporal property is rejected before the search (`liveness_property_error`).

### Bags Operators
| ASCII | Unicode | Description |
|-------|---------|-------------|
| `IsABag(B)` | | Check if B is a valid bag |
| `BagToSet(B)` | | Domain of bag (elements with count >= 1) |
| `SetToBag(S)` | | Create bag from set (each element count = 1) |
| `BagIn(e, B)` | | Whether `e` is in the domain of the bag; as for `\in`, an error when it cannot be compared with an element |
| `EmptyBag` | | Empty bag constant |
| `B1 \oplus B2` | ⊕ | Bag addition (add counts) |
| `B1 \ominus B2` | ⊖ | Bag subtraction (subtract counts) |
| `BagUnion(S)` | | Union of all bags in set S |
| `B1 \sqsubseteq B2` | ⊑ | Bag subset (counts in B1 <= counts in B2) |
| `SubBag(B)` | | Set of all sub-bags of B (max 20 total copies by default; `--max-subbag`) |
| `BagOfAll(F, B)` | | Map an operator, a name or a `LAMBDA`, over a bag; a count that is not added to another is kept as it is, as in TLC |
| `BagCardinality(B)` | | Sum of all counts |
| `CopiesIn(e, B)` | | Number of copies of e in B |

### Bits Module Operators
| ASCII | Description |
|-------|-------------|
| `BitAnd(a, b)` | Bitwise AND |
| `BitOr(a, b)` | Bitwise OR |
| `BitXor(a, b)` | Bitwise XOR |
| `BitNot(a)` | Bitwise NOT (complement) |
| `ShiftLeft(a, n)` | Left shift by n bits (also `LeftShift`, max 63) |
| `ShiftRight(a, n)` | Right shift by n bits (also `RightShift`, max 63) |

### Module Structure
| Keyword | Description |
|---------|-------------|
| `MODULE` | Module declaration. A name defined twice in it is an error, as in SANY, and so is a definition with the name of a constant or variable of the module. As in SANY, a named `INSTANCE` can be repeated for the same module with as many parameters, with a warning; the first one counts, also when it comes from a module that this one extends, from an earlier unnamed `INSTANCE` or from the modules around it, and also before one of a `LET` (there is no warning for a repeat in a nested or imported module). For another module it is an error here, where SANY warns and joins the two: TLA+ does not let a name be defined twice. tla-rs accepts some repeats that SANY refuses: an own definition with the name of an extended one, or of one that an earlier unnamed `INSTANCE` brings; two assumptions of one name; a `CONSTANT` or `VARIABLE` with the name of an earlier theorem or `RECURSIVE` operator, and an assumption with that of a constant or variable; an instance with the name of a `RECURSIVE` declaration; in a nested module, a declaration or theorem with a name of the module around it, a definition with that of an instance or a `RECURSIVE` declaration there, and a module nested in it with that of an earlier one there; and a `LET`, parameter or bound name, or a definition in a proof, that repeats a name of the module |
| `EXTENDS` | Import module. A module sees what it declares, defines and imports: any other name in a definition, an assumption, a named theorem or a `WITH` is an error before the run, as in SANY, and so are an operator that the module of a named `INSTANCE` does not have, `I!Op`, and a name used before its definition, or in it without a `RECURSIVE`. Unlike in SANY, the infix operators of the standard modules (`+`, `\o`) need no import, and these are not checked before the run: a name in a proof, in a theorem without a name or in an `ASSUME`/`PROVE`; a definition that the cfg names on the right of `<-`; the name in front of a selector, `Nope!1`; and names that a module can have from one that is not found |
| `VARIABLE(S)` | State variables |
| `CONSTANT(S)` | Constants |
| `ASSUME` | Evaluated at startup, the ASSUMEs of the modules the spec extends first (also those of a file read in place of a standard module), as in TLC; aborts if any constraint is FALSE, naming its module, line and column. `ASSUME Name == e` also defines `Name`. `Nat` and `Int` are treated there as in the rest of the spec. `ASSUMPTION` is a synonym; an `AXIOM` is not evaluated, as in TLC, and `AXIOM Name == e` only defines `Name`. A module without variables is checked by its ASSUMEs and, as in TLC, by the cfg conditions that are constants, each evaluated once: an `INVARIANT` must be TRUE; a FALSE `CONSTRAINT`, `ACTION_CONSTRAINT` or state-predicate `PROPERTY` is an error, a constraint that is not a constant Boolean is ignored, and an invariant or property that is not (it fails to evaluate, uses `ENABLED`, or is a property that is not a Boolean), or a temporal `PROPERTY`, is checked on the states of the run and needs an initial predicate. A conjunct of a `SPECIFICATION`'s initial predicate written as the name of a definition or constant, or as `TRUE` or `FALSE`, must not be FALSE (the error names it as written) and is dropped when TRUE; one written as an expression is evaluated in the initial state (0 states when FALSE, the empty state and its successors when TRUE). Without such a conjunct the run passes with 0 states, or fails for want of an initial predicate when a condition was kept. A cfg `INIT`, `NEXT` or `VIEW` (other than a number or string) is a cfg error; a definition named `Init` or `Next` does not define a behavior there |
| `RECURSIVE` | Recursive operator (stack overflow protected via `stacker`), at the top level or anywhere in a `LET`, also an infix one (`RECURSIVE _ ++ _`); in a `LET`, a name defined or declared twice, or declared and not defined with the declared arguments, is an error, as in SANY |
| `Op(F(_, _), _ \oplus _, x) == e` | Operator parameters, also infix ones named by a symbol a module may define (`_ \oplus _`, `_ \prec _`, `_ ** _`); the argument for one is an operator name, a `LAMBDA`, or an infix operator written alone (`Op(\cup, +, 1)`) |
| `INSTANCE M WITH p <- e` | Static module instantiation with substitutions; M's definitions, except the `LOCAL` ones, are imported into the module that declares it, in the root or in a module it extends, and keep M's scope |
| `I == INSTANCE M WITH p <- e` | Named instantiation, in the root, in a module it extends, or in an instanced module, named or parameterized (one per instance of that module, with its `WITH` and parameters applied: `I!J!Op`, `A(v)!J!Op`); `I!Op` reaches every definition of M, those M gets through `EXTENDS` and unnamed `INSTANCE` included, and the operators of the standard modules M extends or instances without a name and not `LOCAL` (`I!Len(s)`, `I!Nat`), the infix ones in prefix form (`I!+(a, b)`, `I!\o(s, t)`), but no definition or named instance that M declares `LOCAL` or gets through a `LOCAL INSTANCE` (`I!Op`, `I!\o(s, t)` and `I!J!Op` are then errors, as in SANY, which differs for a `LOCAL` definition that a `RECURSIVE` declares: see [Known Differences](#known-differences-from-tlc)); a named instance of a standard module shows its operators in the same way (`S!Len(s)` and `S!\o(s, t)` with `S == INSTANCE Sequences`) |
| `A(x) == INSTANCE M WITH p <- e` | Parameterized module instantiation, in the root, in a module it extends, or in an instanced module, named or parameterized (`I!A(v)!Op`, `B(u)!A(v)!Op`, the outer arguments first) |
| `A!Op(args)` | Qualified call to instance operator; an argument for an operator parameter (`A!Twice(Inc, 0)` with `Twice(F(_), a) == F(F(a))`) is an operator name of the caller, a `LAMBDA`, a `LET` operator, an operator parameter, or an instance operator (`A!Inc`, `B!J!Inc`; not `P(k)!Inc`, an error as in SANY), and names the caller's operator, not the instance's of the same name |
| `A(x)!Op(args)` | Qualified call to parameterized instance operator, with operator arguments as for `A!Op(args)` |
| `Op!:` | The body of `Op` (a definition, theorem or named assumption), applied to as many arguments as `Op` takes; after a variable, constant, bound name or parameter it is an error, as in SANY. `I!Op!:` has the arity of `I!Op` checked when evaluated |
| `Op!1`, `Op(a)!2!1`, `Op!<<`, `Op!>>`, `Op!(e)`, `Op!lab` | Subexpression names, as SANY numbers the operands of the operator at the top of `Op`'s body: the items of a `/\` or `\/` bullet list, the two operands of an infix operator, grouped by SANY's precedence ranges (`a /\ b /\ c` is `(a /\ b) /\ c`, `1 + 2 * 3` is `1 + (2 * 3)`, `-4 * 2` is `-(4 * 2)`), user-defined `&`, `|` and `$` and `\circ` included, the operand of a prefix or postfix operator, the arguments of an operator call (not of the body it stands for), of the prefix form of an infix operator (`&(a, b)`) and of a call through an instance (`I!Op(a, b)`, `I!+(a, b)`), `IF`'s condition and branches, a `CASE` arm (`!i!1` its guard, `!i!2` its value; the arms after one whose value is a `CASE` without parentheses are that `CASE`'s), a `LET`'s body (with its definitions in scope), the bound sets of a quantifier, `CHOOSE`, set filter or map and function constructor, whose body `!(e1, ..., ek)` selects with the bound names replaced, a function application's function and argument (the tuple of several), a record access's record and field name, the elements of a set or tuple, the field values of a record or record set, `[S -> T]`'s sets, `[A]_v`'s and `WF_v(A)`'s parts, and an `EXCEPT`'s function. the factors of a chain `S \X T \X U`, which is one operator; `!<<` is the first operand and `!>>` the second of an operator with exactly two; a tuple binder `<<p, q>> \in S` binds one name per element; parentheses and labels are not operators; `!lab(e)` selects the labeled expression with the label's parameters replaced. The selected part keeps the scope of the definition it is taken from, so a definition written after it does not capture its parameters or bound names. Works on a definition of the module or a `LET`, also an infix one in prefix form (`\prec(a, b)!1`), one it extends (`Inv!2` of an extended `Inv`), and an operator of an instance (`I!Op!1`, `J(k)!Op(a)!2`, also in an instanced module selecting from its own instances), in every expression (an `ASSUME`, `Init`, `Next`, an invariant, a property). As in SANY, a missing operand, selecting from a variable, constant, bound name or literal, `!i!1` of an `OTHER` arm, an `EXCEPT` past its function, an unknown label and a `!(...)` with the wrong number of arguments are errors. `!@`, a label through an instance (`I!Op!lab`) and a selection from an expression that is itself a subexpression name (`X!1` with `X == Inv!2`) are not supported; some rejections are worded differently from SANY (a label after a positional selector, a base whose definition did not parse) |
| `LET I == INSTANCE M WITH p <- e IN body`, `LET I(x) == INSTANCE M ... IN body` | Instantiation in a `LET`, in the root or any module; the `WITH` expressions may use operator parameters, `LAMBDA` parameters, bound variables and earlier `LET` definitions, and a `LET` definition named like a constant or variable of M is substituted for it. Where the module has an instance of the same name before it, one of its own, one that it imports or one of a module around it, that one applies, as in TLC, with a warning. For an instance of another module this is so only where the first one is of the module itself. Where it is imported or around the module, the one of the `LET` stays if nothing uses a name through it that the first one, or a later one of that name, shows too, and is an error otherwise; TLC joins them. A `WITH` expression can call an operator parameter too (`Ha(q(_)) == LET M == INSTANCE P WITH c <- q(1) IN ...`). It is evaluated at each use of what it is substituted for, so instances whose `WITH` expressions use one another several levels deep can take much longer than in TLC. An operator that an instanced module passes from its own instance (`N!Hp(N!Val)`) is an error when that module is instanced with parameters (`J(e)!F`), where TLC evaluates it |
| `---- MODULE N ----` inside a module `M` | A nested module: it sees the declarations, definitions, instances and imports that `M` writes before it, and is reached by an `INSTANCE N` or `EXTENDS N` written after it in `M`, in the modules nested in `M` later, or in a module that extends `M` (not in one that only instances `M`). Its own declarations, definitions, `ASSUME`s and imports are not in scope in `M`, and it comes before a file `N.tla`. Of a module it instances without a name it sees the definitions, not the variables, constants and `LOCAL` definitions. It cannot define again a name `M` defines before it; where a module that it extends has such a name, it uses that definition. Modules nest up to 256 deep |
| `WITH` targets | Only constants and variables that M, or a module it extends, declares, each once. One that is left out is replaced by what has its name where the `INSTANCE` is written; without that, it is an error, as in SANY, and an identifier operator `preceq` does not count for an infix constant `\preceq`. Not checked: a module nested in one that is only extended, or nested deeper, when nothing uses it, and the number of arguments of an operator that takes the place of a constant operator |
| Order of an unnamed `INSTANCE` | The names it brings in, named instances of the module included, are in scope after it only: a definition, `ASSUME` or `WITH` before it that uses one is an error, as in SANY. A named `THEOREM` is not checked |
| `LOCAL` | Local definitions and instances: only the module that writes one sees it, not the modules extending or instancing that module, nor a cfg directive, except those of the root module. An `INSTANCE` in that module without a `WITH` for a constant or variable takes the `LOCAL` definition of that name, whatever the root names so |
| `Label::` | Action labels (consumed by parser, used for action naming). A label covers everything after it that its expression can take, as in SANY, so labels in `A :: x \/ B :: y` nest. A step takes the innermost label reached through `\/` and `\E`; a label inside a conjunct, `LET`, `IF` or `CASE` of a labeled action gives way to the outer label |

Library modules (modules without Init/Next) are supported for use as instance targets.
Modules written after the root module's closing `====` in the same file can be extended and instanced, as in TLC, when no file of that name is next to the spec or on a search path and no standard module has that name; those written after the module of another file are not visible, as in TLC. Each reads as it would from a file of its own (a `====` inside a comment does not end it, a module nested in another one is not a top-level module, a header after a comment on its line opens it). Between modules a line opens one only when it is a header written in full, `---- MODULE Name ----`, as SANY's grammar requires (tla-rs accepts a header without the closing dashes at the top of a file), and an unterminated `(*` between modules hides the modules after it. Differs from TLC by choice: TLA+ does not define this feature, and tla-rs ignores a module header or closing line inside a comment or a string, also between modules, so a module written only inside a comment is not found, where TLC loads it (open discussion in [tlaplus/tlaplus#1104](https://github.com/tlaplus/tlaplus/issues/1104)).
Stdlib modules (Naturals, Sequences, TLC, etc.) can be used with `LOCAL INSTANCE`.

A file next to the spec with the name of a standard module (`Bags.tla`, `FiniteSets.tla`, `Naturals.tla`, ...) is read in place of that module, as in TLC, by every module that extends or instances it. It gives only what it defines, declares and imports. A definition that it writes as a release of TLC or the book "Specifying Systems" does stays the native operator when every operator it uses is the standard one too, so a copy of the module, also one with definitions added, gives the same results at the same speed. `Len` is the exception: it stays native whatever `Nat` a `Naturals.tla` defines, also where that `Nat` has a negative number and not 0, for which its text gives `Len(<<>>)` another value ([#933](https://github.com/fabracht/tla-rs/issues/933)). The names of parameters, bound variables and `LET` definitions, parentheses, comments and the spelling of an operator (`\leq` or `=<`) make no difference; another order of the operands, or a definition used in place of its text, does. Any other definition has the meaning the file writes, where TLC can differ (see [Known Differences from TLC](#known-differences-from-tlc)). `BagCardinality(B) == Sum(B)` in a `Bags.tla` that takes `Sum` from another module uses that one, and is an error when nothing defines `Sum`, as in SANY. The `Naturals` and `Integers` of the book are known only when the `ProtoReals` and `Peano` next to them are those of the book, token for token, comments and spaces aside. tla-rs cannot redefine `+`, `-`, `*`, `^`, `<`, `>`, `\leq`, `\geq`, `%`, `\div` and `..` (Naturals), the prefix `-` (Integers) and `\sqsubseteq` (Bags). Where a file named like the module that has the symbol, or `Integers.tla` for one of Naturals, defines it in another way, also `LOCAL`, the definition is not used and the symbol keeps its standard meaning, with a warning that names the file and the symbols defined so; a named instance that only such definitions use (`a + b == A!+(a, b)`) is ignored when its module does not parse. In any other module, `ProtoReals` among them, a definition of one of these symbols is a parse error. When another standard module that the spec uses needs an operator that the file leaves out (`Sequences` needs the `Nat` of `Naturals`), that is an error, as in TLC. TLC always loads its own modules `Naturals`, `Integers`, `Sequences` and `TLC` for itself, so it also refuses such a file when the spec uses nothing of the kind. The root module is never read in place of a standard module.

A byte that is not part of a UTF-8 character, as in a file saved in Latin-1, is accepted in comments and strings, and a byte order mark at the start of a module is skipped, as in TLC. Such a byte, or the bytes of a character that is cut short together, is read as the character U+FFFD, also as in TLC, so two strings that differ only in such bytes are equal: save a spec in UTF-8 when its strings have accents.

### Standard Library Modules
| Module | Status |
|--------|--------|
| `Naturals` | ✓ Nat set (infinite: membership is exact, enumerating it is an error), arithmetic operators built-in |
| `Integers` | ✓ Int set (infinite: membership is exact, enumerating it is an error), includes Nat |
| `Sequences` | ✓ All 8 operators: Len, Head, Tail, Append, \o, SubSeq, SelectSeq, Seq(S) (`Seq(S)` membership only) |
| `FiniteSets` | ✓ Cardinality, IsFiniteSet (see the `IsFiniteSet` row above) |
| `TLC` | ✓ 13 of the 14 operators of TLC.tla (`Print`, `PrintT`, `Assert`, `TLCGet`, `TLCSet`, `:>`, `@@`, `Permutations`, `SortSeq`, `RandomElement`, `Any`, `ToString`, `TLCEval`); `JavaTime` is not supported, and `TLCGet` supports only the keys above |
| `Bags` | ✓ All 13 operators |
| `TLCExt` | Partial: `AssertEq`, `TLCNoOp`, `TLCCache` and `TLCGetAndSet` with the TLA+ definitions of TLC's `TLCExt.tla` (shipped with tla-rs), and `Trace`, `TLCGetOrDefault`, `TLCModelValue` and `TLCDefer` native, as TLC's Java overrides, so they have TLC's values. `Trace` is the states, as records of the variables, from an initial state to the current one along the path the search reached it by; in `Init` it fails until every variable is assigned; outside the model checker's state search (for example in `--scenario`) it is an error; it is always the whole path, where TLC 2026.10 sometimes leaves states out of it (in a `CONSTRAINT` or `ACTION_CONSTRAINT` past the second step, and in the invariants of a state outside the `CONSTRAINT`); a fairness action of the `SPECIFICATION` reads it at the state it is evaluated at, as in the state search; evaluating it under `SYMMETRY` fails with "TLCExt!Trace cannot be used with SYMMETRY", because tla-rs evaluates the stored representative where TLC evaluates the state it reached, so no path could both end at the evaluated state and start in an initial state (a spec under `SYMMETRY` that never evaluates it runs as before); in the next state (`Op'`) it ends with the next state after the current one, as in TLC; with a `VIEW` it is the path through the states kept, which is untested against TLC (TLC does not finish such a run). `TLCDefer(e)` is `TRUE` and does not evaluate `e`, as in TLC's model checking. `TLCCache(e, c)` evaluates its expression at every reference, where TLC caches a constant-level expression per value of the closure and a state-level one per state and value of the closure, which shows only through side effects such as `TLCSet`; `PickSuccessor`, `TLCFP`, `AssertError`, `CounterExample`, `ToTrace` and `TLCEvalDefinition` fail with `TLCExt!<name> is not supported by tla-rs` when evaluated. A `TLCExt.tla` next to the spec takes precedence, and its `Trace`, `TLCGetOrDefault`, `TLCModelValue` and `TLCDefer` are native too |
| `Randomization` | Loads; `RandomSubset` and `RandomSetOfSubsets`, which TLC computes at random, fail with `Randomization!<name> is not supported by tla-rs` when evaluated, and so does `TestRandomSetOfSubsets`, which keeps TLC's TLA+ definition in terms of `RandomSetOfSubsets` |
| `Json` | Loads; every operator (`ToJson`, `ToJsonArray`, `ToJsonObject`, `JsonSerialize`, `JsonDeserialize`, `ndJsonSerialize`, `ndJsonDeserialize`) fails with `Json!<name> is not supported by tla-rs` when evaluated |
| `Toolbox` | ✓ `_TETrace`, `_TEPosition` (TLC's TLA+ definitions, meant for the Toolbox's trace explorer; outside it both fail, as in TLC) |
| `Reals` | Loads with TLC's definitions (TLC has no real numbers): the `Integers` operators work, `Real` is the string `"Reals"`, so `x \in Real` and `a / b` (`CHOOSE m \in Real : m * b = a`) fail, and `Infinity` is an unbounded `CHOOSE`, which fails |
| `RealTime` | Loads with TLC's definitions: declares the variable `now` (a spec may declare it again, as TLC accepts with a warning), which `Init` must assign; `RTnow` adds a second `[][...]_now` to a `SPECIFICATION`, which is a cfg error, and `RTBound` uses `\EE`, which fails, as in TLC |
| CommunityModules: `BagsExt`, `CBOR`, `Combinatorics`, `CSV`, `DifferentialEquations`, `DyadicRationals`, `FiniteSetsExt`, `Folds`, `Functions`, `Graphs`, `GraphViz`, `HTML`, `IOUtils`, `Quorum`, `Relation`, `SequencesExt`, `ShiViz`, `Statistics`, `SVG`, `UndirectedGraphs`, `VectorClocks`, and `FiniteSetsExtTheorems`, `FoldsTheorems`, `FunctionTheorems`, `GraphTheorems`, `QuorumTheorems`, `SequencesExtTheorems` | Shipped with tla-rs as published by CommunityModules (MIT, `src/community_modules/LICENSE`), the version TLC 2026.10 loads from `modules.jar`; a file of the same name next to the spec (or on the search path) takes precedence, as on TLC's library path, and an `INSTANCE` or `EXTENDS`, in the root or a module it loads, of a module nested in that file reads the nested module, never a file or the shipped copy (named instances of nested modules are not supported yet, #323). `Json` is tla2tools.jar's (row above). `SequencesExtTheorems` extends tlapm's `WellFoundedInduction`, which is not shipped. Not shipped: `Bitwise`; a copy next to the spec is loaded with its TLA+ definitions (TLC evaluates `&`, `\|`, `^^`, `Not` and `shiftR` through Java overrides). The operators TLC overrides in Java are native, as in TLC with `modules.jar`, whether the module is shipped or next to the spec: `SimplePath`, `AreConnectedIn` and `IsStronglyConnected` of `Graphs`, `SimplePath`, `AreConnectedIn` and `ConnectedComponents` of `UndirectedGraphs` (a graph is a record with set fields `node` and `edge`; edges that are not a pair of nodes are ignored, and a node or endpoint that cannot be compared with the nodes is an error where TLC reads it), `IOEnv` (the process environment as a record, read once per run) and `atoi` (a 32-bit integer, with an optional sign and the decimal digits of any script `Integer.parseInt` accepts) of `IOUtils`; `FoldSet`, `FoldFunction`, `FoldFunctionOnSet`, `FoldSeq` (`op(x, acc)` over the elements in order) and `FoldBag` (`op(acc, x)` once per copy, in domain order), so a non-commutative operator folds in TLC's order (TLC orders sets of sets and tuples of different lengths by size first, tla-rs by value, so folds over them, like `CHOOSE`, can differ); `SetToSeq` (the elements in order; incomparable elements are an error) and `Contains` (both arguments evaluated); `Reduce` of `DyadicRationals`, behind `Half` and `Add` (`num` and `den` divided by their greatest common divisor, negative and zero values included; `gcd(0, 0)` and a divisor past 32 bits are errors, as in TLC). The operators TLC computes only in Java fail with `<Module>!<name> is not supported by tla-rs` when evaluated: `IOExec`, `IOEnvExec`, `IOExecTemplate`, `IOEnvExecTemplate`, `IOSerialize`, `IODeserialize`, `Serialize`, `Deserialize` (`IOUtils`), `CSVWrite`, `CSVWriteRecord`, `CSVRead`, `CSVRecords` (`CSV`), `ToCBOR`, `FromCBOR`, `CBORSerialize`, `CBORDeserialize` (`CBOR`), `ChiSquare` (`Statistics`), `DotDiGraph` (`GraphViz`), `SVGElemToString`, `NodeOfRingNetwork`, `NodesOfDirectedMultiGraph`, `PointOnLine` (`SVG`) and `CausalOrder` (`VectorClocks`). The other operators keep their TLA+ definitions; where TLC's override computes more than the definition does, they fail: `ReplaceAllSubSeqs` of strings, `choose(n, k)` of `Combinatorics` with `k > n` or a factorial past 32 bits (TLC: 0 and the exact binomial); `IsInjective` of a record is TLC's error but evaluates in tla-rs, which stores a function with a string domain as a record. `Integrate` (`DifferentialEquations`, an unbounded `CHOOSE` over the reals) fails; `ShiViz`'s `Host` and `Clock`, meant for the Toolbox's trace explorer, fail outside it, as in TLC. A definition of the same name in a module of another name keeps its TLA+ meaning |
| `Bits` | ✓ All 6 operators: BitAnd, BitOr, BitXor, BitNot, ShiftLeft, ShiftRight (built-ins, known to a module that imports `Bits`) |

---

## Temporal Operators and Liveness

### Temporal Operators
`[]`, `<>`, `~>` and `\cdot` are parsed into the AST but error when evaluated as a state or action expression. They can appear in definitions that are never evaluated (like `Spec`) without causing errors. Temporal formulas are checked as a cfg `PROPERTY` (or with `--check-liveness`) by the tableau engine described below, and fairness comes from the `SPECIFICATION`.

| ASCII | Unicode | Description | Status |
|-------|---------|-------------|--------|
| `[]P` | □ | Always | Parsed, errors if evaluated directly |
| `<>P` | ◇ | Eventually | Parsed, errors if evaluated directly |
| `~>` | | Leads-to | Parsed, errors if evaluated directly |
| `WF_v(A)` | | Weak fairness | ✓ A fairness assumption in a `SPECIFICATION`; an obligation inside a `PROPERTY` |
| `SF_v(A)` | | Strong fairness | ✓ A fairness assumption in a `SPECIFICATION`; an obligation inside a `PROPERTY` |
| `ENABLED A` | | Action enabled | ✓ In invariants, properties, liveness checking and the next-state relation |
| `[A]_v` | | Box action | ✓ As an action (`A \/ UNCHANGED v`), e.g. under `ENABLED`; `[][A]_v` is the temporal form |
| `<<A>>_v` | | Diamond action | ✓ An `A` step that changes `v`: in the next-state relation, under `ENABLED` and in temporal properties |
| `\cdot` | | Action composition | Parsed, errors if evaluated |

The subscript `v` of `WF_v`, `SF_v`, `[A]_v` and `<<A>>_v` may be a variable, a definition, an instance definition (`[][Next]_M!vars`, `WF_M!vars(Next)`, `[][Next]_M(1)!vars`), or any parenthesized expression, tuple or record: `WF_<<x, y>>(A)`, `[A]_(x + y)`, `[A]_[a |-> x]`.

### Tableau Liveness Engine

The tableau engine, the default since 0.16.0 (`--liveness-engine tableau`, MCP `liveness_engine: "tableau"`), checks liveness the way TLC does: it builds the tableau of the property's negation, conjoined with the specification's temporal assumptions, and searches the product of the state graph and the tableau for a fair behavior that satisfies it. Any temporal formula over state predicates and `[][A]_v` / `<<A>>_v` steps is checked, including disjunctions, nested temporal operators (`[](P => []Q)`, `<>(P /\ <>Q)`), negations, `IF` and implications over temporal formulas, conditions on the state (`x = 0 => [](x < 2)`), `\A` / `\E` over constant sets, `ENABLED`, and `WF`/`SF` as obligations (`PROPERTY AInit /\ [][ANext]_v /\ WF_v(A)`). The engine before it, selected with `--liveness-engine legacy`, is described in the sections below marked *legacy engine*; the property classification table applies to both.

With the tableau engine:

- `PROPERTY` conjuncts are classified on their syntax, as TLC does: a state predicate, `[]P` and `[][A]_v` are safety checks as in the table below, and every other conjunct is a liveness property checked whole. `~<>P` is therefore a liveness property, not an invariant. Whether `[]P` is an invariant follows TLC's level bound of `P`: a `LET` counts its definitions as well as its body, and an operator application its arguments as well as the operator's body, used or not, so an action there makes `[]P` a temporal property (`[](LET a == Inc IN ENABLED a)`, `[]En(Inc)`), while `ENABLED` makes its whole operand a state formula (`[](ENABLED Inc)` and `[]En(x)` with a state argument are invariants). `[]P` over an action that is not under `ENABLED` (`[](x' >= x)`, `[]Changed(x)` with `Changed(v) == v' # v`, `[](UNCHANGED y)`) is rejected, as SANY rejects it ("[] followed by action not of form [A]_v"). An operator of an `INSTANCE` (`I!Op`) is taken at the level of its arguments, since the instanced module is not consulted when properties are classified, so `[]I!Op` is an invariant where TLC may find it temporal. The legacy engine classifies a `[]P` that TLC finds temporal as an invariant, reporting the same violation as an invariant violation.
- The `SPECIFICATION`'s temporal conjuncts other than `WF`/`SF` are enforced as assumptions: only behaviors that satisfy them are checked.
- The `SPECIFICATION`'s assumptions may have any temporal shape (`\E x \in S : <>[]P`, `P => <>Q`, `~<>[]P`, calls to temporal operators); with either engine they are no longer folded into the initial predicate.
- A property is translated, and its tableau built, before the state search; one it cannot express is reported as `liveness_property_error`: one that uses `TLCGet`, `RandomElement` or the time built-ins (their value depends on the run, not on a state). A definition without parameters that makes a random choice and reads no state, such as `Edges == RandomElement(SUBSET Pairs)`, has one value for the whole run and may be used. `ENABLED` may appear in state predicates; `ENABLED A` holds when `A` has a successor from the state, and `ENABLED <<A>>_v` when one of those successors changes `v` (`A` may leave unassigned only variables that `v` does not depend on, as in TLC). An operator passed as an argument to another operator (`Gen(A(_), k) == ENABLED A(k)`, called as `Gen(Step, 2)` or with a `LAMBDA`) is substituted into the operator's body. `WF_v(A)` inside a property is an obligation, checked as `[]<>~ENABLED <<A>>_v \/ []<><<A>>_v`, and `SF_v(A)` as `<>[]~ENABLED <<A>>_v \/ []<><<A>>_v`. As in TLC, the top of the negation is split into disjuncts searched one at a time, and conjuncts `[]<>p` and `<>[]p` over a state formula `p` are conditions on the accepting cycle rather than tableau formulas, so a conjunction of many of them stays cheap; a disjunct whose remaining tableau needs more than 4096 nodes is rejected as too large.
- Known differences from TLC: when one search level holds both a state violating a `[]P` conjunct and a transition violating a `[][A]_v` conjunct, tla-rs may report the action property where TLC reports the invariant (the verdict is the same); tla-rs accepts action formulas, `WF`/`SF` included, anywhere in a temporal formula, where TLC accepts only `[]<>A` and `<>[]A`; under `SYMMETRY`, liveness is checked on the graph expanded by the symmetry group (every renaming of every reachable representative state), so tla-rs gives the verdict TLC gives without `SYMMETRY`, while TLC with `SYMMETRY` can report violations that do not exist or miss ones that do (it warns that symmetry is unsound for liveness); when the symmetry group's order times the representative states, or the expanded graph, exceeds `--max-states` (1,000,000 states when none is given), or a `VIEW` is also set, the liveness properties are not checked and the run ends with a liveness error (exit 255), where TLC without `SYMMETRY` gives a verdict. Classification of `\A x \in S : []P(x)` and of operator calls follows current TLC (2026), which treats them as invariants when their level bound, arguments included, is that of a state; TLC 2.19 treated them as temporal properties.

### Property Classification

A cfg `PROPERTY` is split into conjuncts, and each conjunct is checked the way TLC checks it (a bounded `\A x \in S` distributes over the conjuncts of its body):

| Conjunct | Checked as | Reported as |
|----------|-----------|-------------|
| `P` (state predicate) | holds on every initial state | `property_violation`, kind `init` ("violated by the initial state") |
| `[]P` (state predicate) | an invariant, during the safety search | `invariant_violation` naming the property |
| `[][A]_v` | every transition is an `A` step or leaves `v` unchanged | `property_violation`, kind `action` |
| anything else | a liveness property (below), with `--check-liveness`, which a cfg `PROPERTY` turns on | `liveness_violation` naming the property |

An instance operator whose body is temporal, such as `A!Spec` with `A == INSTANCE M WITH y <- f(x)` and `Spec == Init /\ [][Next]_vars /\ WF_vars(Next)` in `M`, is expanded before classification, with the `WITH` substitutions applied, as TLC does for a refinement property: `A!Init` is checked on the initial states, `[][A!Next]_(A!vars)` on every transition, and `WF_(A!vars)(A!Next)` is a liveness obligation (tableau engine only; the legacy engine rejects `WF`/`SF` in a `PROPERTY`). Parameterized instances (`\A p \in S : A(p)!Spec`) are expanded the same way. An `ENABLED` written in an instanced module, and so the `ENABLED` of its `WF`/`SF`, binds the instanced module's own variables, as in TLA+ and TLC: with `WITH y <- x % 2` (or `y <- 0`, `y <- K`, a tuple, record or function, or two variables mapped to the same one), `ENABLED A` asks whether some next value of `y` makes `A` true, with `y` holding the value of `x % 2`, not whether some next value of `x` does. This holds for named, parameterized, unnamed and nested instances, in invariants, actions and properties, and for an action of an instance the module itself declares (`ENABLED J!Next` in `M` with `J == INSTANCE N WITH y <- q` in `M`: the `ENABLED` binds `M`'s `q`, not what the root maps `q` to). As in TLC, `ENABLED` binds primed variables by name: in a primed argument passed to such an `ENABLED` (`I!En(x')`), `x'` is the primed module variable when the module declares a variable `x`, and is bound apart from the module's variables otherwise. An action passed as an operator argument (`B(A)` with `B(d) == ENABLED d`) keeps the substitutions applied, as TLC evaluates it, and so does an operator defined by a `LET` that encloses the `ENABLED` (`LET A == y' = y + 1 IN ENABLED A`). The same holds over an instance a `LET` in the module declares (`LET J == INSTANCE N WITH y <- q IN ENABLED J!Next`, or `ENABLED (LET J == ... IN ENABLED J!Next)`): TLC agrees, except that it applies the root's substitutions first to an `ENABLED` directly under such a `LET` in an invariant (see [CONFORMANCE.md](CONFORMANCE.md)). A name an operator parameter, quantifier or `LET` binds where the action is written or inside it is not the module's definition of that name, so `ENABLED (\E Foo \in S : ...)`, `WF_v(Act(1))` with `Act(Foo) == ...`, or `WF_v(r' = r + Sum(1) /\ q' = q)` with `RECURSIVE Sum(_)` and `Sum(Foo) == ...`, binds the module's variables even when the module also defines `Foo`. The legacy liveness engine rejects such a refinement property, as it rejects `WF`/`SF` in a `PROPERTY`, and a cfg `SPECIFICATION` whose `WF`/`SF` comes from an instance that maps a variable to an expression, whose fairness it cannot apply; the tableau engine checks both.

With the legacy engine, before classification the property is normalized: operators and `LET` definitions whose bodies are temporal are expanded (parameterized ones included, as are tuple binders `\A <<i, j>> \in S \X S`), `[][]P` and `<><>P` collapse, negation is pushed through `[]`, `<>`, `/\`, `\/`, `=>` and quantifiers (`~<>P` becomes `[]~P`, and is then reported as an invariant violation where TLC reports a temporal property violation), and an antecedent or `IF` condition that does not depend on the state is moved inside the temporal operators (`g => <>P` becomes `<>(g => P)`). A condition depends on the state when it refers to a variable, `ENABLED`, `TLCGet`, `RandomElement` or the time, directly or through definitions. A quantifier around a temporal formula must range over a set that does not depend on the state (TLC rejects it too).

With the legacy engine, any conjunct the checker cannot represent — a `WF`/`SF` formula, an action-level formula other than `[][A]_v`, a temporal formula guarded by a condition on the state (`P => []Q`), or a temporal shape outside the liveness table — is a config-time error rather than being skipped. A disjunction `<>P \/ <>Q` is checked as `<>(P \/ Q)` and `[]<>P \/ []<>Q` as `[]<>(P \/ Q)`, which are equivalent; a disjunction of state predicates is one state predicate; any other disjunction with a temporal disjunct (`x = 1 \/ <>P`, `[]P \/ []Q`, `[]<>P \/ <>[]Q`) is a config-time error that points to the tableau engine. As in TLC, these checks also cover states and transitions outside a cfg `CONSTRAINT`: such a state is checked against the invariants and initial-state predicates, and the transition into it against the action properties and, with `--check-refinement`, the refinement, but it is not explored. Every state is checked when it is generated, as in TLC: a state inside the `CONSTRAINT` the first time it is found, a state outside it every time a step reaches it. On a successor the `CONSTRAINT` is evaluated first, then the invariants, then the action properties and the refinement step; on an initial state the invariants come before the initial-state predicates and the refinement's `Init`. When several checks fail, the first in that order is the one reported, as in TLC. A step into such a state also counts toward whether a `WF`/`SF` action is enabled. Under `--continue`, every invariant and action property violation is recorded; an initial-state property violation stops the check, as in TLC. A state that violates several invariants counts once, for the first in declaration order, as in TLC's `-continue`; a transition that violates several action properties counts each of them, while TLC reports only the first. A successful run lists the properties it checked (`properties_checked` in `--json` and MCP output).

With a cfg `SPECIFICATION`, the specification's temporal conjuncts are assumptions, as in TLC: `WF`/`SF` restrict the checked behaviors to fair ones, and other temporal conjuncts (such as `<>P`) are never checked as properties. The tableau engine enforces those other conjuncts as assumptions; the legacy engine does not restrict the checked behaviors with them, so a liveness violation it reports under such a specification may be one the assumption excludes, which it warns about at load time. Under both engines, a conjunct that cannot be translated (a `CASE` with temporal branches, `TLCGet`, a quantifier over a set that depends on the state or cannot be enumerated) is an error that names it, and only when a liveness property is checked: a run that checks only safety properties does not need the assumptions, as in TLC. Without a cfg that defines the behavior (`SPECIFICATION` or `INIT`/`NEXT`), the behavior is `Spec`, or else the only definition with a temporal formula and a name that ends in `Spec`: under `--check-liveness` its fairness, and any conjunct that holds a fairness condition, is assumed, and its other temporal conjuncts are still checked as properties, with a deprecation warning. A definition the cfg lists under `PROPERTY` is never the behavior, and one that is only an operator of an instance (`RefinedSpec == A!Spec`), also through other names, is it only when it is called `Spec`. The other `*Spec` definitions are neither assumed nor checked, nor is any when there are several with different temporal conjuncts and no `Spec`, and a warning names them.

### Liveness Property Forms (legacy engine)

With `--check-liveness`, a liveness property is checked against fair behaviors via SCC analysis. Supported forms and the cycle that witnesses a violation:

| Form | Checked as | Violated by |
|------|-----------|-------------|
| `<>P` | Eventually | a fair behavior that never reaches `P`: a path of `¬P` states from an initial state into a fair `¬P` cycle |
| `[]<>P` | Infinitely often | a reachable fair cycle whose states are all `¬P` |
| `<>[]P` | Stable-eventually | a reachable fair cycle containing any `¬P` state |
| `P ~> Q` | Leads-to | a reachable `P ∧ ¬Q` state followed by a path of `¬Q` states into a fair `¬Q` cycle; the `P` state may come before the cycle |
| `[](P => <>Q)` | Leads-to | checked as `P ~> Q` when `P` and `Q` are state predicates |

The liveness graph models the implicit stuttering that `[][Next]_vars` always permits — every state gets a stutter self-loop, and weak/strong fairness rules out the cycles it would otherwise create. An agent that may stall forever therefore needs no explicit `\/ UNCHANGED vars` disjunct to be considered.

Fairness follows TLC. `WF_v(A)` and `SF_v(A)` count only `A` steps that change the subscript `v`, so `WF_x(A)` is vacuous for an `A` that never changes `x`. Whether `A` is enabled in a state is decided from the action itself, as in TLC, so `A` can be enabled where the specification's next-state relation never takes it. Enabledness and the steps that take `A` evaluate `A` in its own order, as TLC does, so a `LET` definition or an operator argument of `A` that fails (`LET g == f[x, "Stationary"] IN x = 5 /\ g = 0 /\ ...` with `"Stationary"` outside `f`'s domain) is an error only in a state where `A` reaches it. A strongly connected set of states that enables `A` but never takes it can still contain a cycle that is fair to `SF_v(A)` by avoiding every `A`-enabled state; such cycles are found and checked. When a cfg defines the behavior with `SPECIFICATION` or `INIT`/`NEXT`, fairness comes only from the named `SPECIFICATION` (none with `INIT`/`NEXT`), never from other `*Spec` definitions in the module.

### Quantified Temporal Properties (legacy engine)

Temporal properties may be quantified over a constant set (requires `--check-liveness`; declared via a cfg `PROPERTY`, or in the module's `Spec` without a cfg).

| Form | Handling |
|------|----------|
| `\A x \in S : <>P(x)` / `\A x \in S : P(x) ~> Q(x)` | Expanded to one liveness property per element of `S`; all must hold. |
| `\A x \in S : []P(x)` / `\A x \in S : [][A(x)]_v(x)` | Checked as the invariant `\A x \in S : P(x)` / one action property per element of `S` (the subscript may depend on `x`). |
| `\E x \in S : <>Q(x)` | Normalized to `<>(\E x \in S : Q(x))` and checked as a single liveness property. |
| `\E x \in S : []<>Q(x)` | Normalized to `[]<>(\E x \in S : Q(x))` and checked as a single liveness property. |
| `\E x \in S : P(x) ~> Q(x)` (other existential bodies) | Not supported. In a cfg `PROPERTY` it is a config error; inside a `SPECIFICATION` it is an assumption that is not enforced. |

`S` must evaluate to a constant set. Without a cfg that defines the behavior, a `*Spec` definition a `PROPERTY` names, `Spec` included, is checked whole, its `WF`/`SF` too, and none of it is assumed.

---

## Not Implemented ✗

### Proof Constructs
- `THEOREM`, `LEMMA`, `PROPOSITION`, `COROLLARY` - `THEOREM Name == e` defines `Name` for expressions (as in SANY), but a cfg directive cannot name it (as in TLC); the proof and unnamed theorems are skipped
- `ASSUME ... PROVE`, also nested in the assumptions of another (`ASSUME NEW P(_), ASSUME NEW n \in Nat, P(n) PROVE P(n+1) PROVE ...`), with `NEW`, `CONSTANT`, `VARIABLE`, `STATE`, `ACTION` and `TEMPORAL` declarations and `LET` in the assumptions - Parsed and skipped
- `PROOF`, `BY`, `OBVIOUS`, `OMITTED`, `QED`, `SUFFICES`, `HAVE`, `TAKE`, `WITNESS`, `PICK`, `CASE`, `USE`, `HIDE`, `DEF`, `DEFS`, `ONLY` - Parsed and skipped
- Proof steps (`<1>1.`, `<1>a.`, `<+>`, `<*>`, etc.) - Parsed and skipped; a definition in a step (`<1> DEFINE f == ...`, `<1> f == ...`, or `f == ...` on the line after a lone `<1>1.`) is local to the proof

### Other Missing
| Feature | Description |
|---------|-------------|
| User-defined postfix operators | A definition such as `a^+ == a + 1` does not parse. Infix definitions work, both backslash names (`a \prec b == a < b`) and symbols (`a ** b == a * b`, `a (/) b == a \div b`). Each user-defined infix operator has SANY's precedence (see Operator Precedence): `\prec` ranks with `=`, `\star` with `*`. Infix definitions work in a `LET` too (`LET a \succ b == a > b IN 2 \succ 1`). An infix operator and an identifier of the same letters are two names (`a \o b == e` beside `o == 7`), and a module defines an infix operator once, by any of its synonyms (`\o` and `\circ`, `(+)` and `\oplus`). `&`, `\|` and `$`, otherwise built in or unused, can be defined like any other symbol (`a & b == a * b`, `a $ b == a - b`), and an infix operator can be applied in prefix form to two arguments, as SANY allows: `&(a, b)`, `\o(s, t)`, `-(a, b)` (`a - b`; `-(a)` is the prefix minus). Through an instance of a user module, `I!&(a, b)` and `I!\prec(a, b)` apply its definition and `I!+(a, b)` or `I!\o(s, t)` the operator of a standard module it extends; `N!+(a, b)` with `N == INSTANCE Naturals` and `S!\o(s, t)` with `S == INSTANCE Sequences` work too, and `Op!+(a, b)` where `Op` is not an instance is an error, as in SANY. A module cannot define a symbol of the standard modules that has its own meaning in tla-rs, such as `+` or `*` (`a + b == ...` does not parse). |
| `-+->` | The "while-plus" operator does not parse. |

---

## Unicode Support

### Fully Supported
| Unicode | ASCII Equivalent |
|---------|------------------|
| ∧ | `/\` |
| ∨ | `\/` |
| ¬ | `~` |
| ⇒, ⟹ | `=>` |
| ∈ | `\in` |
| ∉ | `\notin` |
| ⊆ | `\subseteq` |
| ⊂ | `\subset` |
| ⊇ | `\supseteq` |
| ⊃ | `\supset` |
| ∪ | `\cup` |
| ∩ | `\cap` |
| × | `\times` |
| ≤ | `<=` |
| ≥ | `>=` |
| ≠ | `/=` |
| ∃ | `\E` |
| ∀ | `\A` |
| ⊕ | `\oplus` |
| ⊖ | `\ominus` |
| ⊑ | `\sqsubseteq` |
| ≡ | `<=>` |
| ↦ | `\|->` |
| → | `->` |
| ⁺ | `^+` |
| □ | `[]` |
| ◇ | `<>` |
| ⟨ ⟩ | `<< >>` |
| ÷ | `\div` |
| ≜ | `==` |
| ⊢ | `\|-` |
| ⊣ | `-\|` |
| ⊨ | `\|=` |
| ‖ | `\|\|` |
| ‼ | `!!` |
| ⁇ | `??` |
| … | `...` |
| ≔ | `:=` |
| ⩴ | `::=` |

### Not Supported
`⟺` and `∖` are rejected, as TLC also rejects them.

---

## Known Gaps

Everything listed under **Fully Implemented** above parses and evaluates, with these exceptions, each described in its row or section:

- `JavaTime` is not supported, and `TLCGet` supports only seven string keys.
- Listing the elements of `SUBSET` is limited to sets of 20 elements, `Permutations` to 10 and `SubBag` to 20 copies by default.
- `Nat`, `Int`, `Seq(S)` and `STRING` support membership only, as in TLC: enumerating one is an error.
- The temporal operators cannot be evaluated as actions.
- The constructs listed under **Not Implemented** and the Unicode forms under **Not Supported** are not available.

---

## Known Differences from TLC

Current behavior where tla-rs and TLC disagree on the same input. For the operators on `Nat` and `Int`, the case of [CONFORMANCE.md](CONFORMANCE.md#when-tla-rs-and-tlc-differ) that applies is "TLA+ or its grammar settles it": a set TLC cannot enumerate is a documented limit of TLC, so tla-rs keeps the right answer where it can compute it and reports an error where it cannot.

| Input | tla-rs | TLC |
|-------|--------|-----|
| `Nat`, `Int` | Infinite sets. A quantifier, `CHOOSE` or an assignment (`x' \in Nat` before `x'` has a value) over one, or over an infinite set built from it, is an error, as in TLC. The difference is in the questions that TLC answers by enumerating the set and tla-rs from the way it is built, in the rows below: `\E n \in Nat \ Int : P` is FALSE and `\E f \in [Nat -> {1}] : P` has one `f` to test, and `\E m \in {}, n \in Nat : P` is FALSE before `Nat` is reached. Membership is exact, as in TLC: `1000 \in Nat` and `-1000 \in Int` are TRUE, also through `\notin`, `\subseteq`, a definition such as `S == Nat`, `SUBSET Nat`, `[a : Nat]`, `[D -> Nat]`, `Seq(Nat)`, `Nat \X Nat`, `Nat \ S`, `Nat \cup S`, `{n \in Nat : P}` and the domain of a function `f[n \in Nat]`. `Nat \cap S` and `S \ Nat` are built from the elements of `S`, and `Cardinality(Nat)` is an error | Infinite sets; enumerating them is an error |
| A union, intersection or difference of `Nat`, `Int` and finite sets | The infinite set it is, which can be compared like `Nat`: `Nat \cap Int = Nat` and `Nat \cup {5} = Nat` are TRUE | Error when the result is compared or enumerated |
| `S \subseteq T`, `S \in SUBSET T` and `S = T` with an infinite `S` or `T` | Decided when both are sets of integers (`Nat \subseteq Int` is TRUE, `Nat \subseteq 0..100` and `Nat = 0..100` are FALSE), when the way they are built shows it (`{n \in Nat : P} \subseteq Int`, `Seq(Nat) \subseteq Seq(Int)`, `Nat \X Nat \subseteq Int \X Int`), or when an integer from -100 to 100 tells them apart. Otherwise an error: `{n \in Nat : n < 5} = 0..4` needs every natural, and so does ordering two such sets in a set of them, as in `{A, B}` | Error: enumerating `S`, or comparing `Nat` with a set that is not overridden |
| `Nat` or `Int` in the value of a state variable, such as `Init == s = Nat` | Accepted: `1000 \in s` is TRUE | Error: "the value of a variable contains Nat" |
| `v \in {e : n \in Nat}` or `v \in UNION S` with an infinite `S` | TRUE when an `n` from -100 to 100 shows it, otherwise an error: `1000 \in {2 * n : n \in Nat}` | Error: the set is not enumerable |
| `[n \in Nat \|-> 0] = [n \in Nat \|-> 0]`, `f \in [Nat -> S]` with an `f` over `Nat` | Decided for a function whose expression is constant, such as `[s \in STRING \|-> 5]`: it is in `[STRING -> T]` exactly when `5 \in T`, and equals another such function when the values are equal. For any other function, TRUE only for the equality of two built the same way, FALSE when the value at an integer from -100 to 100 tells, and otherwise an error | Error: computing the number of elements of `Nat` |
| A function over an infinite set where a sequence, record or bag is expected | What reads one element works (`CopiesIn(3, b)`, `BagUnion({b})[3]`, `FoldFunctionOnSet(+, 0, f, 1..3)`), and so do `IsABag` of a function whose expression is constant and `BagToSet`. What needs every element (`BagCardinality`, `(+)`, `Len`) is an error, and so is asking whether `[n \in {m \in Nat : P} \|-> e]` is a pair or a sequence | `BagUnion` of one bag and `FoldFunctionOnSet` work; the other operators on bags are an error |
| `v \in S \X T` where `v` is not a function, such as `5 \in Nat \X Nat` | Error, as in TLC; a function that is not a pair, such as `[a \|-> 1]`, gives FALSE | Error for a record too |
| An integer below -2^31 or above 2^31 - 1, such as `3000000000` or `65536 * 65536` | Used like any other integer: integers have 64 bits, and `+`, `-`, `*` and `^` report an error when the result needs more | Error: "TLC can't handle a number this big" or "Overflow when computing", a documented limit |
| `x + 1 = x'` in `Next`, `0 = x` in `Init` (the variable on the right) | Assigns it, as `x' = x + 1` and `x = 0` do | Error: the variable is undefined; TLC assigns only a variable on the left of `=` |
| `UNCHANGED Op(y)` with `Op(a) == a` or `Op(a) == <<a, a>>` in `Next`, without another conjunct for `y'` | Assigns `y'`, as `Op(y') = Op(y)` says what it is | Error: the variable is undefined; TLC does not look into a call for the variables that `UNCHANGED` assigns |
| `(x = 1)'` in `Next` | Assigns `x'`, as `x' = 1` does | Error: the variable is undefined |
| A primed variable read before a later conjunct assigns it | `f'[1] = 0 /\ f' = f` and `f'[1] \in S /\ f' = f` are as with the conjuncts in the other order, when `S` can be enumerated. Without a conjunct that gives `f'` its value they are an error as in TLC, because nothing says what the other parts are: write `f' = [f EXCEPT ![1] = 0]`. The same holds for an action of an instance `WITH y <- f[i]` that assigns `y`. Other reads, such as `x' > 0 /\ x' = 1` or `x' = y' /\ y' = 1`, are an error on the default engine | Error for all of them: the variable is undefined; TLC evaluates conjuncts from left to right |
| A conjunct of `Next` without primed variables that an earlier disjunct or witness already makes TRUE, before every variable has its next value, such as `Next == x < 2 /\ (x >= 0 \/ 1 \div 0 = 1) /\ x' = x + 1` | The disjuncts and witnesses after the first true one are not evaluated, as in an invariant, so an error in one of them is missed. The states found are the same. One with a side effect (`TLCSet`, `Print`, `PrintT`, `Assert`) is evaluated on the default engine, and skipped too with `TLA_ENGINE=inference`, which treats such a conjunct of `Init` in the same way | Evaluates every disjunct and witness, so this is an error: "The second argument of \div is 0" |
| `\E <<p, q>> \in S : P`, `\A` and `{e : <<p, q>> \in S}` where a member of `S` is a pair written as a function, such as `[k \in {1, 2} \|-> 0]` | Bound like `<<0, 0>>`, which it equals | Error: "Argument mismatch in operator application" |
| A tuple of bound names, as in `\E <<p, q>> \in S : P`, `\A`, `CHOOSE` and `{<<p, q>> \in S : P}`, where a member of `S` is no pair, such as `<<1, 2, 3>>`, `[k \in {2, 3} \|-> 0]` or a model value | Only the pairs in `S` are bound, so `\E <<p, q>> \in {<<0, 2, 3>>} : p = 0` is FALSE. A member that cannot be compared with a pair (a string, a number, a set, a record with two fields) is an error; `{e : <<p, q>> \in S}`, and `[<<p, q>> \in S \|-> e]` where it is evaluated, give an error for any member that is no pair | Error for any member that is no pair, when it reaches one before the result is decided: "Argument mismatch in operator application". In a filter over a set it enumerates, TLC v1.8.0 (rev 7c00e6c) passes over tuples of another length, as tla-rs does, while TLC 2026.10.03 (rev 1813307) binds the first elements of a longer tuple and reports an index error for a shorter one |
| `WF_v(A)`, `SF_v(A)` where `A` leaves a variable of `v` free, as `WF_<<x, y>>(x' = x + 1)` | In a `SPECIFICATION`, checked where the steps in the state graph show whether `A` is enabled, otherwise an error; in a `PROPERTY`, an error | Error: "does not specify the primed value of the variable y" |
| A property that holds trivially, such as `<>[]TRUE => TRUE` or `\A x \in {} : []<>P` | Checked: it holds | Error for some of them: "Temporal formula is a tautology" (`<>[]TRUE` passes) |
| Many fairness conditions, such as 36 `SF` conjuncts | Checked | Error: "exceeds the maximum supported size in disjunctive normal form" |
| A cfg `INVARIANT` with no variable that is FALSE, such as `Inv == 1 > 2` | Invariant violation in an initial state | Startup error: "The invariant of Inv is equal to FALSE" |
| `B1 (+) B2` and `BagCardinality(B)` with a count of 0 or less | The module's definition: `[x \|-> 1] (+) [x \|-> 0] = [x \|-> 1]` | Error: "should be a bag" |
| `BagIn(e, B)` and `CopiesIn(e, B)` where the count of `e` is no positive integer | The module's definition, which only asks for the domain of `B`: `BagIn("a", [a \|-> 0])` is TRUE and `CopiesIn("a", [a \|-> "b"])` is `"b"` | FALSE for a count of 0 or less, and an error for one that is no integer: "should be a bag". With a copy of the module's definitions TLC gives the values of tla-rs |
| A file next to the spec named like a standard module that defines one of its operators in another way, such as `Cardinality(S) == 7` in `FiniteSets.tla` | The file's definition: `Cardinality({1})` is 7 | Its Java override of that operator, which it finds by the names of the module and the operator: `Cardinality({1})` is 1. The same definition in a module of another name, or of an operator without an override, counts. Both keep the standard meaning of the symbols that tla-rs cannot redefine (`+`, `..`), tla-rs with a warning |
| `BagOfAll(LAMBDA v : 2, B)`: the operator's body is a numeral or a string | The module's definition | Error: "The first argument of BagOfAll should be an operator" (`LAMBDA v : 1 + 1` works) |
| `a / b` without `Reals` | Integer division, with a warning | Parse error with `Integers`: `/` is real division, defined only in the Reals module, which TLC cannot evaluate (with `Reals` both fail) |
| A set holding values of different kinds, such as `{1, "a"}` | Built and used like any other set; only a comparison or membership test that reaches a member it cannot compare, and that no difference between comparable values settles, is an error, so `{1} = {1, "a"}` is one and `{} = {1, "a"}` is FALSE | Error when it orders the members (`Cardinality({1, "a"})`, `\E x \in {1, "a"} : P`, `{} = {1, "a"}`); `x \in {1, "a"}` errors only when a member before the match cannot be compared with `x` |
| A comparison TLC's order decides: two sets, functions or records that differ in a part of comparable kinds and also in a part TLC cannot compare | FALSE whatever the order: the error only when no difference between comparable values settles the answer, as in `{1, "a"} = {1}`. So `{<<2, M>>, <<1, 1>>} = {<<2, N>>, <<1, "a">>}`, `{<<1>>, <<0, 1>>} = {<<"a">>, <<9, 9>>}`, `{<<2, 1>>, <<3, 1>>} = {<<2, "x">>, <<4, "x">>}`, `[val \|-> "none", type \|-> "req"] = [val \|-> 0, type \|-> "ack"]` and `{<<"a", 1>>, <<"b", 1>>} = {<<"a", "x">>, <<"b", 2>>}` are FALSE | Pairs the parts in its order (strings by first use in the run, model values first, sets and functions by size first) and stops at the first that differs, so those are errors; `[qyy : {2, 3}, qzz : {1}] = [qyy : {2, 4}, qzz : {"x"}]` is FALSE because it compares the field sets part by part, while `[qzz : {1}, qyy : {2, 3}] = [qzz : {"x"}, qyy : {2, 4}]` is an error |
| `x \in S`, each element of `A` in `A \cap S` and `A \ S`, and a record or function in `[a : S]`, `[D -> R]`, `S \X T`, `SUBSET S`, `Seq(S)` | The error when `x` is not a member of `S` and cannot be compared with one of its members, or when no part of `x` is outside its set and some part cannot be compared. So `1 \in {"a", 1}` is TRUE, and `{"b", 1} \in SUBSET {"a"}` and `[qyy \|-> "x", qzz \|-> 5] \in [qzz : {1}, qyy : {2, 3}]` are FALSE. `{1, "a"} \ {1}` is an error and `{1} \ {"a", 1}` is `{}`. Each part is looked for alone, so `{1, 2} \subseteq {"a"}` is an error, as in TLC, although it is FALSE whatever `1 = "a"` is | Compares members, fields and values in its order and stops at the first decision (every member of a set written out up to the match, a binary search of a set it has ordered), so those three are errors. The error for an ordered set reads "Attempted to compare string "x" with non-string: 2" where tla-rs gives the equality message |
| A set whose members TLC cannot order, such as `{[a \|-> 1], <<2>>}` | Built and compared like any other set | Error when it orders the members: "Attempted to compare integer with non-integer: "a"" |
| `Nat = {1}`, `Int = S` | FALSE (unequal sets) | Error: comparing `Nat` or `Int` with a set that is not overridden |
| `TLA_ENGINE=inference`: a comparison or membership test of values of different kinds in `Init` or `Next`, such as `Init == x = 0 /\ x # "a"`, `Init == y = "a" /\ y = <<1>>`, `Init == x = 0 /\ (1 = "a") = FALSE` or `Init == x = 0 /\ ~("a" \in Nat)`, and the elements of `S` in `S \cap T` and `S \ T` in `Init`, such as `Init == x = 0 /\ {x} \ {"a"} = {0}` | FALSE, wherever it appears in `Init` or `Next` (directly, through an operator parameter or a LET), since the engine tests every candidate value against the whole predicate and cannot tell an assignment from a comparison: the first, third and fourth `Init` pass silently, the second has no initial state. It is an error in an `Init` that the engine leaves to the default engine, such as `x \in 0..1 /\ (x = "z" \/ y = 1)`. An error from evaluating an operand, such as the set `F["a"]` in `3 \in F["a"]` with `DOMAIN F = {1, 2}`, is still raised. Invariants and the default engine raise the error | Error: equality of a value with one of another kind |
| `TLCGet("action")`, `TLCGet("spec")` | Error: unknown key | Supported |
| `RECURSIVE F(_)` followed by `LOCAL F(n) == e` in an extended or instanced module | `F` is `LOCAL`: a use of `F` or `I!F` in another module is an unknown name, and the module extending it may define its own `F` ([CONFORMANCE.md](CONFORMANCE.md#documented-differences)) | `F` is exported as if `LOCAL` were not written, so the use works and the second definition is "Multiply-defined" |
| An invariant, a constraint or a definition without parameters that reads the search only through `TLCGetOrDefault`, such as `C1 == TLCGetOrDefault(1, 0) < 3`, or `C1 == c < 3` with the cfg `c <- R` and `R == TLCGetOrDefault(1, 0)`, or only through an operator given as an argument, such as `C2 == Ap(LAMBDA n : TLCGet("level")) < 3` with `Ap(G(_)) == G(0)` | Evaluated at each use, with the value of the register or the level there | Taken for a constant and evaluated once, before the search, so the invariants `C1` and `C2` hold even when the register or the level reaches 3. With a variable in the same definition (`c < 3 /\ x = x`) it is evaluated in each state. A constant replaced by `Ap(LAMBDA n : TLCGet("level"))` has one value too |
| A definition without parameters that sets a named register in `Init` or `Next`, such as `D == TLCSet("s:a", 1) \/ TLCSet("s:a", 2)` | Sets the register at each use and leads to a state for each disjunct, as `D == TLCSet(1, 1) \/ TLCSet(1, 2)` and the formula written in place of `D` do | `D` is TRUE, found before the search, and no use of it sets the register. The formula written in place of `D` sets it |
| `D == TRUE \/ TLCSet(1, 2)`, whose evaluation sets no register, in an instanced module that declares constants or variables | One value, and the `TLCSet` never runs, as for such a definition of the root module | Walked where another definition of that module uses it, so the `TLCSet` runs, and so is one of a parameterized instance at each use. One value as `I!D` for an instance without parameters |
| cfg `CONSTANT c <- D` with `D == TLCGet("level")`, or with `Trace` of `TLCExt` in `D`: `c` on the two sides of a step, also a constant with arguments, `c(1)` | The same value, since a constant is the same in every state: `c' = c` and `UNCHANGED c` are TRUE, and `[A]_c` as a `PROPERTY` holds for any `A` | `c'` and the `c` of the subscript after the step have the next level or trace, so `[][c' = c]_x` and `[][FALSE]_c` are violated, and an action with `UNCHANGED c` is never taken |
| cfg `CONSTANT c <- D`, and a use of `D` by its own name, where `D` reads the search | Evaluated at each use, as `c` is | `D` has one value and only `c` changes: with `D == TLCGet("level")` the invariant `D < 3` holds when `c < 3` is violated |
| `D'` under `ENABLED`, with `D == TLCGet("level")` | The level of the current state plus one, as outside `ENABLED` | 1 in every state, so `ENABLED (x' = x + 1 /\ D' = D + 1)` is always FALSE where the action itself can be taken, and a `WF` or `SF` of that action asks for nothing |
| cfg `CONSTANT c <- D` where `D` reads `TLCGet("distinct")`, `"generated"`, `"diameter"`, `"queue"` or `"stats"`, or reads the level and also sets a register | Evaluated at each use | Error before the search: "substitutes constant c with non-constant D" |
| cfg `CONSTANT c <- D` where the evaluation of `D` needs `c` itself | An error once 1,000 of these evaluations are nested in one another. Fewer can end, when a register that `D` sets decides so | A StackOverflowError when the Java stack is full, for a small `D` after more than 200 and less than 1,000 |
| A module with a constant that the root extends, and a module extending it that the root instances with another value for the constant: `EXTENDS N1` and `INSTANCE N3 WITH c <- "with"`, where `N1` has `CONSTANT c` and `U1 == <<c>>`, and `N3` extends `N1` and has `U3 == <<U1, c>>` | `U3` is `<<<<"with">>, "with">>`: the substitution reaches what `U3` uses | `<<<<"cfg">>, "with">>`: the value of `U1` that TLC has for the root, with the constant of the cfg |
| Two named instances of one name that a module sees, its own `I == INSTANCE A` and that of a module it imports, `I == INSTANCE B` | `I!Op` is that of the module's own `I` | Each `I!Op` is a name for itself, so one that both have can be that of `B`, and one that only `B` has is found too |
| A definition of an instance that chooses at random, `D == RandomElement(1..n)` and `E == D * 2` with `I == INSTANCE M WITH n <- 5` | One value for the whole run, as for a definition of the root, so `I!E = I!D * 2` is TRUE. In an instance with arguments or in a `LET`, another element at each use | Another element at each of these uses, so `I!E = I!D * 2` can be FALSE |
| cfg `CONSTANT c <- D` with `D == RandomElement(S)` | `c` has one value for the whole run, as a constant has in TLA+, so `c = c` is TRUE | Another element at each use, so `c = c` can be FALSE |
| `JavaTime` | Error | Current time |
| cfg `ALIAS` and `_RL_REWARD` | Ignored, with the warning "not yet supported, ignoring" | Supported |
| cfg `_POSSIBLE` and `_PERIODIC` | An error, since they can change the verdict | Supported |
| cfg `POSTCONDITION`, `POSTCONDITIONS` | Evaluated in order after a search that ends or finds a violation, up to the first that is FALSE or fails, with the final `TLCGet` statistics and `TLCSet` registers (`"level"` is 0) and no state in scope. One that is undefined, takes parameters or is a constant expression is an error before the search, and `ENABLED` in one is an error | The same, but the first three are errors only after the search, and `ENABLED` is evaluated in a state without values |
| An `Init` that no state satisfies, such as `x = 0 /\ x > 1` | Passes with a warning and 0 states, since a specification without behaviors satisfies every property, also a constant one that is FALSE. With `TLA_ENGINE=inference`, which can miss states, the error "no initial states found" | Passes with 0 states; an invariant or property that is a constant equal to FALSE, or a constant next-state relation, is an error before the search |
| An `Init` that is a constant, such as `FALSE` | Error: "no initial states found" when it is FALSE, an unassigned variable otherwise | Error: "The initial predicate Init cannot be a constant" |
| `VIEW` together with `SYMMETRY` | A state is left out when the view of any renaming of it has been found, as *Specifying Systems* describes it | The view of one renaming is compared, and which one depends on the names of the variables, so more states can be kept |
| Liveness under a `VIEW` | When the `VIEW` merges states, or gives one state several values, liveness is checked on all the states of the specification, explored a second time without the `VIEW`, so the verdict is the one without it. An error in a property or in the fairness on any of them ends the run. The limits of the second search are `--max-depth`, `--max-states` (when none is given, 10,000 states or 4 times the states kept, whichever is larger), counting the states found, not only those explored, and the memory its values and steps take (about 150 MB or 4 times what the first search holds, whichever is larger; with `TLA_ENGINE=inference` it is tested only between two states). It takes about as long as a search of that many states without the `VIEW`, which can be much longer than the one with it; `--max-states` shortens it, and one that reaches `max_seconds` of the MCP server ends the run without a verdict. Over another limit, or when `Next` or a constraint fails in a state the `VIEW` leaves out, the states kept are checked, with a warning that says why and that the verdict can be wrong. With `SYMMETRY` too, liveness is an error. Under a `VIEW` with unboundedly many values, such as one that reads the level without a `CONSTRAINT` on it, the search never ends, so a violated property is not reported | Checked on the states kept. *Specifying Systems* (page 244) warns that the answer can be wrong. It is also checked during the search, so TLC can report a violation in one that never ends |
| Liveness under `SYMMETRY` | Checked on the graph expanded by the symmetry group (TLC's verdict without `SYMMETRY`) | Unsound for liveness (TLC warns) |

---

## Test Results (Official Examples)

Numbers are from the 0.24.4 CLI on the specs in `test_cases/official/`, with the constants and flags given (a spec with its own cfg is run with it); where marked, TLC finds the same number of distinct states.

| Spec | Status | Notes |
|------|--------|-------|
| CarTalkPuzzle | ✓ | Constant module (no variables), `N=40`, `P=4`: checked by its ASSUMEs, 0 states (TLC: 0) |
| DieHard | ✓ | Finds the solution: `NotSolved` violated after 14 states explored, 7-state trace |
| EWD840 | ✓ | Termination detection, `N=2`, `--allow-deadlock`: 54 states (TLC: 54) |
| Hanoi | ✓ | `D=3`, `N=3`: finds the solution, `NotSolved` violated with an 8-state trace |
| HourClock | ✓ | 12 states |
| MissionariesAndCannibals | ✓ | `Missionaries={m1,m2,m3}`, `Cannibals={c1,c2,c3}`: 64 states |
| Prisoners | ✓ | `Prisoner={"a","b","c"}`, `Counter="a"`: 70 states (TLC: 70) |
| Queens | ✓ | `N=4`, `--allow-deadlock`: 785 states (TLC: 785) |
| Reachability | ✓ | `Nodes={1,2,3}`, `Succ=1 :> {2} @@ 2 :> {3} @@ 3 :> {}`, `--allow-deadlock`: 7 states |
| SimpleAllocator | ✓ | `Clients={c1,c2}`, `Resources={r1,r2}`: 64 states |
| TCommit | ✓ | Transaction commit, `RM={r1,r2}`, `--allow-deadlock`: 12 states |
| TwoPhase | ✓ | Two-phase commit: 56 states with `RM={r1,r2}`, 288 with the three RMs of its cfg |
| Voting | ✓ | Bounded via `MaxBallot` constant (599 states, its cfg) |
| Paxos | ✓ | Bounded via `MaxBallot` constant (3921 states, its cfg) |

---

## References

- [tree-sitter-tlaplus](https://github.com/tlaplus-community/tree-sitter-tlaplus)
- [vscode-tlaplus](https://github.com/tlaplus/vscode-tlaplus)
- [Specifying Systems](https://lamport.azurewebsites.net/tla/book-02-08-08.pdf)
- [Learn TLA+](https://learntla.com)
- [TLA+ Summary](https://lamport.azurewebsites.net/tla/summary-standalone.pdf)
- [TLC.tla source](https://github.com/tlaplus/tlaplus/blob/master/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/TLC.tla)
