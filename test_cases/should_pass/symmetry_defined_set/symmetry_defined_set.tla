---- MODULE symmetry_defined_set ----
EXTENDS TLC, Naturals
CONSTANT a, b
VARIABLE x
S == {a, b}
Sym == Permutations(S)
Init == x \in S
Next == x' \in S
====
