---- MODULE symmetry_value_override ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == Permutations({a, b})
Init == x \in {a, b}
Next == x' \in {a, b}
====
