---- MODULE init_recursion_unsettled ----
EXTENDS Naturals
VARIABLES x, y
RECURSIVE R(_)
R(n) == IF y = n THEN x = n ELSE R(n + 1)
Init == y \in 0..70 /\ R(0)
Next == UNCHANGED <<x, y>>
Inv == y < 70
====
