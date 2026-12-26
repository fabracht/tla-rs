---- MODULE view_liveness_register ----
EXTENDS Naturals, TLC
VARIABLES x, y
vars == <<x, y>>
ASSUME TLCSet(1, 0)
Init == x = 0 /\ y = 0
Next == /\ TLCGet(1) < 4 /\ TLCSet(1, TLCGet(1) + 1)
        /\ x' = (x + 1) % 2 /\ y' = y + 1
Spec == Init /\ [][Next]_vars
V == x
P == <>[](y < 3)
====
