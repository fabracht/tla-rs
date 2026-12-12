---- MODULE init_operator_membership ----
EXTENDS Naturals
VARIABLES a, b
Start(v) == v \in {5, 6}
Init == Start(a) /\ b = 0
Next == UNCHANGED <<a, b>>
====
