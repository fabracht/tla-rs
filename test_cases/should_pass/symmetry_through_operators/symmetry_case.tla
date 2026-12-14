---- MODULE symmetry_case ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == CASE TRUE -> Permutations({a, b, c}) [] OTHER -> {}
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
