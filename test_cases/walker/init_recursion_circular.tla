---- MODULE init_recursion_circular ----
EXTENDS Naturals
VARIABLES x, y
RECURSIVE R(_)
R(n) == IF y = n THEN x = n ELSE R(n + 1)
Init == R(0) /\ y = x
Next == UNCHANGED <<x, y>>
====
