---- MODULE enabled_primed_argument_instance_property ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE EnabledPrimedInner
Act == x < 3 /\ x' = x + 1
Init == x = 0
Next == Act \/ UNCHANGED x
Spec == Init /\ [][Next]_x /\ WF_x(Act)
P == [](x < 3 => ENABLED (Act /\ ~I!En(x')))
====
