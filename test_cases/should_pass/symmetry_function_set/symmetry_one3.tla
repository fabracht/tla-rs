---- MODULE symmetry_one3 ----
EXTENDS TLC, Naturals
CONSTANT a, b, c
VARIABLE x
Sym == {[v \in {1, 2} |-> v]}
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
