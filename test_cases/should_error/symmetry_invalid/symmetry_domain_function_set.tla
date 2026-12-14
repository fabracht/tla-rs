---- MODULE symmetry_domain_function_set ----
EXTENDS TLC, FiniteSets
CONSTANT a, b, c
VARIABLE x
Sym == DOMAIN [f \in [{a, b} -> {a, b}] |-> 1]
Init == x = a
Next == x' \in {a, b}
Inv == x = a
====
