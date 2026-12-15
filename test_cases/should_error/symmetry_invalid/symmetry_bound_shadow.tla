---- MODULE symmetry_bound_shadow ----
EXTENDS TLC, FiniteSets
CONSTANT a, b, c
VARIABLE x
Sym == UNION {P : P \in {[{a, b, c} -> {a, b, c}]}}
P == Permutations({a, b, c})
Init == x \in {a, b}
Next == x' \in {a, b}
====
