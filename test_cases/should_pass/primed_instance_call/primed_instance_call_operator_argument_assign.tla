---- MODULE primed_instance_call_operator_argument_assign ----
EXTENDS Naturals, PrimedApply, PrimedYDef
G(z) == y' = 2
Init == x = 0
Next == Apply(G)
====
