---- MODULE symmetry_set_difference ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == Permutations({a, b}) \ {}
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
