---- MODULE symmetry_record_function_set ----
EXTENDS TLC, FiniteSets
CONSTANT a, b, c
VARIABLE x
Sym == [f |-> [{a, b} -> {a, b}]].f
Init == x \in {a, b}
Next == x' \in {a, b}
====
