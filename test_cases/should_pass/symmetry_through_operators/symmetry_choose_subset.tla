---- MODULE symmetry_choose_subset ----
EXTENDS TLC, FiniteSets
CONSTANT a, b, c
VARIABLE x
Sym == CHOOSE s \in SUBSET Permutations({a, b}) : Cardinality(s) = 2
Init == x \in {a, b}
Next == x' \in {a, b}
====
