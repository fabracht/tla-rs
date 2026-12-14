---- MODULE AssertView ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
V == IF x < 2 THEN x ELSE Assert(FALSE, "v")
====
