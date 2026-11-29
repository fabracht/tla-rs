---- MODULE primed_enabled_Psublet ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE M2 WITH y <- LET z == x IN ENABLED (z = 1 /\ x' = 0)
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ I!Chk
====
