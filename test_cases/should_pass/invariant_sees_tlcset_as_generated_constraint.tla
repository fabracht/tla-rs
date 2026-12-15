---- MODULE invariant_sees_tlcset_as_generated_constraint ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Next == x < 3 /\ x' \in {x + 1, x + 2} /\ TLCSet(1, x')
Inv == x = 0 \/ TLCGet(1) = x
Con == x < 3
====
