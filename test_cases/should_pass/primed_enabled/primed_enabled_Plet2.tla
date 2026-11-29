---- MODULE primed_enabled_Plet2 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (LET z == x IN ENABLED (x' = z) /\ z = 1)'
====
