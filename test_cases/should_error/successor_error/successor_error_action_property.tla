---- MODULE successor_error_action_property ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 5 /\ x' = x + 1
g == [i \in 0..3 |-> TRUE]
P == [][g[x']]_x
====
