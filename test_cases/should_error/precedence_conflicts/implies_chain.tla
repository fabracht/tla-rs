---- MODULE implies_chain ----
VARIABLE x
P == x => x => x
Init == x \in BOOLEAN /\ P
Next == UNCHANGED x
====
