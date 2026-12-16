---- MODULE invariant_sees_tlcset_as_generated_view ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0 /\ TLCSet(1, 0)
Next == x < 2 /\ x' = x + 1 /\ y' \in {1, 2} /\ TLCSet(1, y')
Inv == x = 0 \/ TLCGet(1) = y
V == x
====
