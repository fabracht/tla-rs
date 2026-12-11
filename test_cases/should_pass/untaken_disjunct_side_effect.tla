---- MODULE untaken_disjunct_side_effect ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0) /\ (x = 0 \/ TLCSet(1, 5))
Next == x < 2 /\ x' = x + 1
Inv == TLCGet(1) = 0
====
