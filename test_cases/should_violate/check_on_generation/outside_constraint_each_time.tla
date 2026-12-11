---- MODULE outside_constraint_each_time ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x < 2 /\ x' = 2
Inv == x /= 2
SC == x /= 2
====
