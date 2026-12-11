---- MODULE symmetry_variable_set ----
EXTENDS TLC, FiniteSets, Naturals, Sequences
CONSTANT a, b
VARIABLE x
Sym == {x}
Init == x \in {a, b}
Next == x' \in {a, b}
====
