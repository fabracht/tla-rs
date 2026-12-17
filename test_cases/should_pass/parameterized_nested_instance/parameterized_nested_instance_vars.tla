---- MODULE parameterized_nested_instance_vars ----
EXTENDS Naturals
VARIABLES a, b
P(s, m) == INSTANCE PVMid WITH y <- s, M <- m
Init == a = 0 /\ b = 0
Next == \/ P(a, 2)!Step /\ P(b, 3)!Stay
        \/ P(b, 3)!J!Inc /\ P(a, 2)!J!Keep
TypeOK == a \in 0..2 /\ b \in 0..3
Enabled == /\ P(a, 2)!J!CanInc = (a < 2)
           /\ (ENABLED P(b, 3)!J!Inc) = (b < 3)
           /\ (ENABLED P(a, 2)!Step) = (a < 2)
====
