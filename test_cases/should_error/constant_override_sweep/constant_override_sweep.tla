---- MODULE constant_override_sweep ----
EXTENDS Naturals
CONSTANTS N
VARIABLE x
Base == 99
D == N
Init == x \in 1..Base
Next == UNCHANGED x
====
