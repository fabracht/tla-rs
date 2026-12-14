---- MODULE symmetry_union_subset ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == UNION SUBSET Permutations({a, b, c})
Init == x \in {a, b}
Next == x' \in {a, b}
====
