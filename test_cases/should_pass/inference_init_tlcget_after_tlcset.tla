---- MODULE inference_init_tlcget_after_tlcset ----
EXTENDS Integers, TLC
VARIABLE x
Init == TLCSet(1, 3) /\ x = TLCGet(1)
Next == UNCHANGED x
Inv == x = 3
====
