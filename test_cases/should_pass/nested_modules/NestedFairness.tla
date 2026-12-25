---- MODULE NestedFairness ----
EXTENDS Naturals
VARIABLE x
---- MODULE Counter ----
VARIABLE y
Step == y' = (y + 1) % 3
Fair == WF_y(Step)
====
C == INSTANCE Counter WITH y <- x
INSTANCE Counter WITH y <- x
Spec == x = 0 /\ [][C!Step]_x /\ C!Fair
UnnamedSpec == x = 0 /\ [][Step]_x /\ Fair
Live == []<>(x = 2)
====
