---- MODULE symmetry_instance_cycle ----
EXTENDS TLC, FiniteSets
CONSTANT a, b, c
VARIABLE x
A == INSTANCE SymmetryCycleLib
Sym == A!Op
Init == x \in {a, b}
Next == x' \in {a, b}
====
