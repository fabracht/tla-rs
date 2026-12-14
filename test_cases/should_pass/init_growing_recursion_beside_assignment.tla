---- MODULE init_growing_recursion_beside_assignment ----
EXTENDS Naturals
VARIABLE x
RECURSIVE R(_, _)
R(n, a) == IF n = 0 THEN a = 1 \/ TRUE ELSE R(n - 1, a + a)
Init == x \in 0..3 /\ R(x, x)
Next == UNCHANGED x
====
