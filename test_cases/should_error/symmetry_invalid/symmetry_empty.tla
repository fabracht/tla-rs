---- MODULE symmetry_empty ----
EXTENDS TLC
CONSTANT a, b
VARIABLE x

Sym == {}
Init == x \in {a, b}
Next == x' \in {a, b}
====
