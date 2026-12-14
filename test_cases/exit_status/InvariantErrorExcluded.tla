---- MODULE InvariantErrorExcluded ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Constr == x < 2
Inv == IF x = 2 THEN {} ELSE TRUE
====
