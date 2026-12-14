---- MODULE inference_init_tlcget_counter_operator ----
EXTENDS Integers, TLC
VARIABLE x
Bump == TLCSet(1, 0) /\ TLCSet(1, TLCGet(1) + 1)
Assign(v) == x = v
Init == Bump /\ Assign(TLCGet(1))
Next == UNCHANGED x
Inv == x = 1 /\ TLCGet(1) = 1
====
