---- MODULE symmetry_unused_argument ----
EXTENDS TLC, FiniteSets, Naturals
CONSTANT a, b
VARIABLE x
F(p) == {a, b}
Sym == Permutations(F(x))
Init == x \in {a, b}
Next == x' \in {a, b}
====
