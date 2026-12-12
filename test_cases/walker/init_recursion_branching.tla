---- MODULE init_recursion_branching ----
EXTENDS Naturals
VARIABLES x, y
RECURSIVE R(_)
R(n) == IF n >= y THEN x = n ELSE R(n + 1) \/ R(n + 2)
Init == y \in 0..10 /\ R(0)
Next == UNCHANGED <<x, y>>
====
