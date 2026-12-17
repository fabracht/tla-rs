---- MODULE parameterized_instance_alias_names ----
EXTENDS Naturals
VARIABLE v
P(c) == INSTANCE PAMid WITH d <- c
PJ(J) == INSTANCE PAMid WITH d <- J
PQ(Q, x) == INSTANCE PAMid WITH d <- Q + x
Init == v = 0
Next == v' = 1 - v
LeafName == <<P(2)!Q(3)!Get, P(2)!J!Get, P(4)!Q(5)!Get, P(2)!GetQ(3), P(2)!GetJ>> = <<6, 3, 20, 6, 3>>
AliasName == /\ PJ(2)!J!Get = 3 /\ PJ(2)!GetJ = 3
             /\ PQ(1, 1)!Q(3)!Get = 6 /\ PQ(1, 1)!GetQ(3) = 6
====
