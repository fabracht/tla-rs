---- MODULE symmetry_function_argument_function_set ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANT a, b, c
VARIABLE x
Sym == [i \in {{f : f \in [{a, b, c} -> {a, b, c}]}} |-> i][[{a, b, c} -> {a, b, c}]]
Init == x \in {a, b}
Next == x' \in {a, b}
====
