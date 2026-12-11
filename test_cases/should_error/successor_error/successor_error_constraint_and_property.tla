---- MODULE successor_error_constraint_and_property ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 6 /\ x' = x + 1
g == [i \in 0..3 |-> TRUE]
h == [i \in 0..3 |-> TRUE]
Low == h[x]
P == [][g[x']]_x
====
