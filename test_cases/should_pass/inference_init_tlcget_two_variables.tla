---- MODULE inference_init_tlcget_two_variables ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == /\ TLCSet(1, 2)
        /\ x \in 1..TLCGet(1)
        /\ TLCSet(2, x * 10)
        /\ y \in {TLCGet(2), TLCGet(2) + 1}
Next == UNCHANGED <<x, y>>
Inv == y \in {x * 10, x * 10 + 1}
====
