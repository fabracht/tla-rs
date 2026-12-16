---- MODULE invariant_sees_tlcset_as_generated ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' \in {1, 2} /\ TLCSet(1, x')
Inv == x = 0 \/ TLCGet(1) = x
====
