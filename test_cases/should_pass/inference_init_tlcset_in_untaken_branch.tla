---- MODULE inference_init_tlcset_in_untaken_branch ----
EXTENDS Integers, TLC
VARIABLES y, x
ASSUME TLCSet(1, 2)
Init == /\ x \in {1, 2}
        /\ IF x = 100 THEN (TLCSet(1, 50) /\ y = 7) ELSE y = TLCGet(1)
Next == UNCHANGED <<x, y>>
Inv == y = 2
====
