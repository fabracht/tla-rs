---- MODULE symmetry_numbers ----
EXTENDS TLC
CONSTANT a, b
VARIABLE x

Sym == {1}
Init == x \in {a, b}
Next == x' \in {a, b}
====
