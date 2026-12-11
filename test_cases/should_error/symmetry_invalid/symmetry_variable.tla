---- MODULE symmetry_variable ----
EXTENDS TLC
CONSTANT a, b
VARIABLE x

Sym == Permutations({x})
Init == x \in {a, b}
Next == x' \in {a, b}
====
