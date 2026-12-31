---- MODULE symmetry_range ----
EXTENDS Integers, TLC
CONSTANT a, b
VARIABLE x

Sym == {1..2}
Init == x \in {a, b}
Next == x' \in {a, b}
====
