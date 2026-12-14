---- MODULE inference_branch_tlcset_once ----
EXTENDS Naturals, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0 /\ TLCSet(1, 0)
Next == x' = x /\ ((x = 99 /\ y' = (IF TLCSet(1, TLCGet(1) + 1) THEN 10 \div x ELSE 0)) \/ y' = 1)
Inv == TLCGet(1) <= 1
====
