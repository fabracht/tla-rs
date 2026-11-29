---- MODULE next_error_actions ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inc == x < 2 /\ x' = x + 1
Boom == x = 2 /\ x' = CHOOSE y \in {} : TRUE
Next == Inc \/ Boom
====
