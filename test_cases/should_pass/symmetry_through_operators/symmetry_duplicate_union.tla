---- MODULE symmetry_duplicate_union ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == Permutations({a, b}) \cup Permutations({a, b})
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
