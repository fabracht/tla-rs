---- MODULE init_recursive_disjunction ----
EXTENDS Naturals
VARIABLES x
RECURSIVE R(_)
R(n) == IF n = 0 THEN FALSE ELSE (x = n \/ R(n - 1))
Init == R(3)
Next == UNCHANGED x
Inv == x \in {1, 2, 3}
====
