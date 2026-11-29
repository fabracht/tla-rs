---- MODULE primed_enabled_E2 ----
EXTENDS Naturals
VARIABLE x
A == x = 0 /\ x' = 0
Init == x = 0
Next == x' = 1 /\ (ENABLED A)'
====
