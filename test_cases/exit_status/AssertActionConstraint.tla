---- MODULE AssertActionConstraint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
C == Assert(x' < 2, "ac")
====
