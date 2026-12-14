---- MODULE inference_init_tlcget_in_else_branch ----
EXTENDS Integers, TLC
VARIABLE x
Init == TLCSet(1, 2) /\ IF 1 = 2 THEN (TLCSet(1, 50) /\ x = 1) ELSE x = TLCGet(1)
Next == UNCHANGED x
Inv == x = 2
====
