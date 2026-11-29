---- MODULE primed_enabled_Plet ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (LET z == x IN ENABLED (z = 1 /\ x' = 0))'
====
