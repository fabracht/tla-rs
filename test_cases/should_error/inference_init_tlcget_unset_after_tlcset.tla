---- MODULE inference_init_tlcget_unset_after_tlcset ----
EXTENDS Integers, TLC
VARIABLE x
Init == TLCSet(1, 3) /\ x = TLCGet(2)
Next == UNCHANGED x
====
