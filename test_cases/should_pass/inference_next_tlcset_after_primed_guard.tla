---- MODULE inference_next_tlcset_after_primed_guard ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0 /\ TLCSet(6, 0)
Next == x < 2 /\ x' = x + 1 /\ TLCSet(6, 99) /\ y' = TLCGet(6)
Inv == y \in {0, 99}
====
