---- MODULE View ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == /\ x < 4 /\ x' = x + 1 /\ y' \in {0, 1}
     \/ /\ x = 4 /\ UNCHANGED <<x, y>>
V == x
====
