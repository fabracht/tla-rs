---- MODULE inference_next_tlcset_in_untaken_case_branch ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 2)
Next == CASE x = 100 -> (TLCSet(1, 50) /\ x' = 7)
          [] OTHER -> x' = TLCGet(1)
Inv == x \in {0, 2}
====
