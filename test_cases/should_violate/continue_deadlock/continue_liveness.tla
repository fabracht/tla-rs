---- MODULE continue_liveness ----
EXTENDS Naturals
VARIABLES x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
InvSafe == x < 2
Live == <>(x = 5)
====
