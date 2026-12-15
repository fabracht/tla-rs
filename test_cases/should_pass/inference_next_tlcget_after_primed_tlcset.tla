---- MODULE inference_next_tlcget_after_primed_tlcset ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Bump(v) == TLCSet(6, v)
Next == /\ x < 2
        /\ x' = x + 1
        /\ Bump(x' * 10)
        /\ y' = TLCGet(6) + 1
Inv == y = 0 \/ y = x * 10 + 1
====
