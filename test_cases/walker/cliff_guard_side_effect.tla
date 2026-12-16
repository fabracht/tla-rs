---- MODULE cliff_guard_side_effect ----
EXTENDS Naturals, TLC
VARIABLE x
Guard == \A i \in 1..24 : (i > 0 \/ i < 100)
Init == x = 0 /\ TLCSet(1, 0)
Next == Guard /\ x' = 1 /\ TLCSet(1, TLCGet(1) + 1)
Inv == TRUE
====
