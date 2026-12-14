---- MODULE symmetry_filter_of_permutations ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == {f \in Permutations({a, b, c}) : TRUE}
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
