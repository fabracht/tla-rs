---- MODULE enabled_primed_argument_operator_argument ----
EXTENDS Naturals
VARIABLE x
Apply(F(_), v) == F(v)
G(b) == ENABLED (b = 1 /\ x' = 0)
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ Apply(G, x')
====
