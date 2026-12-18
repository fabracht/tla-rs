---- MODULE enabled_primed_argument_operator_argument_property ----
EXTENDS Naturals
VARIABLE x
Apply(F(_), v) == F(v)
G(a) == ENABLED (a = x + 1 /\ x' = 0)
Act == x < 3 /\ x' = x + 1
Init == x = 0
Next == Act \/ UNCHANGED x
Spec == Init /\ [][Next]_x /\ WF_x(Act)
P == [](x < 3 => ENABLED (Act /\ ~Apply(G, x')))
====
