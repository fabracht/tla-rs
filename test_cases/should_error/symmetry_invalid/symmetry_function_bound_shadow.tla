---- MODULE symmetry_function_bound_shadow ----
EXTENDS TLC, FiniteSets
CONSTANT a, b, c
VARIABLE x
Sym == [P \in {[{a, b, c} -> {a, b, c}]} |-> P][[{a, b, c} -> {a, b, c}]]
P == Permutations({a, b, c})
Init == x \in {a, b}
Next == x' \in {a, b}
====
