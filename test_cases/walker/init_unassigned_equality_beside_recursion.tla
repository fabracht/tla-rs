---- MODULE init_unassigned_equality_beside_recursion ----
EXTENDS Naturals
VARIABLES x, y
RECURSIVE R(_, _)
R(n, a) == IF n = 0 THEN a = 1 \/ TRUE ELSE R(n - 1, a + a)
Init == y \in 0..3 /\ x = y /\ R(x, x)
Inv == x # 2
Next == UNCHANGED <<x, y>>
====
