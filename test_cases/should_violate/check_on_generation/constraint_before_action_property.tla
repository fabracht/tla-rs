---- MODULE constraint_before_action_property ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 6 /\ x' = x + 1
h == [i \in 0..3 |-> TRUE]
Low == h[x]
P == [][x' < 4]_x
====
