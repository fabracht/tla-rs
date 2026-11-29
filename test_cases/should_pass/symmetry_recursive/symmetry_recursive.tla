---- MODULE symmetry_recursive ----
EXTENDS TLC
CONSTANT a, b
VARIABLE x
RECURSIVE Sym
Sym == Permutations({a, b}) \cup Sym
Init == x \in {a, b}
Next == x' \in {a, b}
====
