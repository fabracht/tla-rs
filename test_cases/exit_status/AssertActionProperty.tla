---- MODULE AssertActionProperty ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Prop == [][Assert(x' < 2, "p")]_x
====
