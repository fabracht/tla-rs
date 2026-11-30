---- MODULE constant_override_last_value ----
EXTENDS Naturals
CONSTANTS N
VARIABLE x
Base == 99
Init == x \in 1..Base
Next == UNCHANGED x
Inv == N = 3
====
