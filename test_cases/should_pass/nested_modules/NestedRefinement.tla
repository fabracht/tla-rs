---- MODULE NestedRefinement ----
EXTENDS Naturals
VARIABLE x
---- MODULE Counter ----
VARIABLE y
Step == y' = (y + 1) % 3
Count == y = 0 /\ [][Step]_y /\ WF_y(Step)
====
A == INSTANCE Counter WITH y <- x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x /\ WF_x(x' = (x + 1) % 3)
Ref == A!Count
====
