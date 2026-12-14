---- MODULE InvariantErrorExplored ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Constr == x < 3
Inv == IF x = 2 THEN {} ELSE TRUE
====
