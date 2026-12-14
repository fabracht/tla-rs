---- MODULE AssertNext ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == (x < 3 /\ Assert(x < 2, "boom") /\ x' = x + 1) \/ (x = 3 /\ UNCHANGED x)
====
