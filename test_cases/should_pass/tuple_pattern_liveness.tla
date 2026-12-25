---- MODULE tuple_pattern_liveness ----
EXTENDS Naturals
VARIABLE x
Pairs == {<<0, 1>>, <<2, 0, 5>>}
Init == x = 0
Move == \E <<p, q>> \in Pairs : x = p /\ x' = q
Leave == \E <<p, q>> \in {<<1, 2, 3>>} : x = p /\ x' = q
Next == Move \/ Leave
Spec == Init /\ [][Next]_x /\ WF_x(Move) /\ WF_x(Leave)
NeverLeaves == ~ENABLED Leave
Reached == \A <<p, q>> \in Pairs : <>(x = q)
Settles == \E <<p, q>> \in Pairs : <>[](x = q)
OnlyPairs == [][\E <<p, q>> \in Pairs : x = p /\ x' = q]_x
====
