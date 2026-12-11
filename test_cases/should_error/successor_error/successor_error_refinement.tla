---- MODULE successor_error_refinement ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 5 /\ x' = x + 1
g == [i \in 0..3 |-> i]
A == INSTANCE SuccessorErrorAbstract WITH y <- g[x]
====
