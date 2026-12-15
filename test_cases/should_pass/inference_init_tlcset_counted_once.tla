---- MODULE inference_init_tlcset_counted_once ----
EXTENDS Integers, TLC
VARIABLES x, y
ASSUME TLCSet(1, 0)
Init == /\ TLCSet(1, TLCGet(1) + 1)
        /\ x \in {1, 2}
        /\ y = TLCGet(1)
Next == UNCHANGED <<x, y>>
Inv == y = 1
====
