---- MODULE InvariantErrorInit ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == (CHOOSE y \in {} : TRUE) = 1
====
