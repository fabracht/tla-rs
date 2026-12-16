---- MODULE next_continuation_side_effect ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Next == x < 2 /\ (x > -1 \/ x > -2) /\ TLCSet(1, TLCGet(1) + 1) /\ x' = x + 1
Inv == TLCGet(1) <= 2
====
