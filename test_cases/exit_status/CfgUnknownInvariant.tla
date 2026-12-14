---- MODULE CfgUnknownInvariant ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x < 3 /\ x' = x + 1) \/ (x = 3 /\ UNCHANGED x)
Inv == x <= 3
====
