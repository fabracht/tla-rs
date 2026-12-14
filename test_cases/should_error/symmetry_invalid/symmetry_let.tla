---- MODULE symmetry_let ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == LET S == {a, b, c} IN Permutations(S)
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
