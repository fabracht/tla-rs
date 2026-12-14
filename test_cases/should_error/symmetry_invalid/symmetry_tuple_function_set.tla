---- MODULE symmetry_tuple_function_set ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == <<[{a, b, c} -> {a, b, c}]>>[1]
Init == x \in {a, b}
Next == x' \in {a, b}
====
