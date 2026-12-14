---- MODULE inference_init_tlcget_in_exists ----
EXTENDS Integers, TLC
VARIABLE x
Init == TLCSet(1, 0) /\ \E v \in {1, 2} : TLCSet(1, TLCGet(1) + v) /\ x = TLCGet(1)
Next == UNCHANGED x
Inv == x \in {1, 3}
====
