---- MODULE primed_enabled_E1 ----
EXTENDS Naturals
VARIABLE x
A == x = 1 /\ x' = 2
Init == x = 0
Next == x' = 1 /\ (ENABLED A)'
====
