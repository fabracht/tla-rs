---- MODULE symmetry_function_set ----
EXTENDS TLC
CONSTANT a, b
VARIABLE x

Sym == {[v \in {a, b} |-> v]}
Init == x \in {a, b}
Next == x' \in {a, b}
====
