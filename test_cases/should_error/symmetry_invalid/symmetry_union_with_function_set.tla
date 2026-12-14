---- MODULE symmetry_union_with_function_set ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == UNION {[{a, b} -> {a, b}], Permutations({a, b})}
Init == x \in {a, b}
Next == x' \in {a, b}
====
