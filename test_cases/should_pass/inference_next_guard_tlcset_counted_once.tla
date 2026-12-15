---- MODULE inference_next_guard_tlcset_counted_once ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Next == TLCSet(1, TLCGet(1) + 1) /\ x' = (x + 1) % 2
Inv == TLCGet(1) <= 1
====
