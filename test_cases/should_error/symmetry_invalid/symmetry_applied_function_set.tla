---- MODULE symmetry_applied_function_set ----
EXTENDS TLC, FiniteSets
CONSTANT a, b, c
VARIABLE x
F == [i \in {1} |-> [{a, b} -> {a, b}]]
Sym == F[1]
Init == x \in {a, b}
Next == x' \in {a, b}
====
