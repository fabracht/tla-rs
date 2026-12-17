---- MODULE primed_instance_call_operator_argument ----
EXTENDS Naturals, PrimedApply, PrimedYDef
G(z) == y' = 2
Init == x = 0
Next == x' \in 0..2 /\ Apply(G)
====
