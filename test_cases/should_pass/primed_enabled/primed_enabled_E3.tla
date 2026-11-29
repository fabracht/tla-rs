---- MODULE primed_enabled_E3 ----
EXTENDS Naturals
VARIABLE x
A == x' = x + 1 /\ x' < 3
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (ENABLED A)'
====
