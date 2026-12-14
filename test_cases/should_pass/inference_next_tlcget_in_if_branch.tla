---- MODULE inference_next_tlcget_in_if_branch ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ IF TLCSet(6, x + 1) THEN x' = TLCGet(6) ELSE x' = 0
Inv == x \in 0..2
====
