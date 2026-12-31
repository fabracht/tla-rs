---- MODULE symmetry_number_constant ----
EXTENDS Integers, TLC
CONSTANT a, b, c
VARIABLE x

Sym == {c}
Init == x \in {a, b}
Next == x' \in {a, b}
====
