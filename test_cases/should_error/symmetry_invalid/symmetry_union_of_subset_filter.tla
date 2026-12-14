---- MODULE symmetry_union_of_subset_filter ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == UNION {s \in SUBSET Permutations({a, b, c}) : TRUE}
Init == x \in {a, b}
Next == x' \in {a, b}
====
