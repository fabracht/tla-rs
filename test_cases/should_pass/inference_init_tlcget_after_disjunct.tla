---- MODULE inference_init_tlcget_after_disjunct ----
EXTENDS Integers, TLC
VARIABLE x
Init == (TLCSet(1, 1) /\ x = 0) \/ x = TLCGet(1)
Next == UNCHANGED x
Inv == x \in {0, 1}
====
