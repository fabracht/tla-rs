---- MODULE view_liveness_initial ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y \in {0, 1}
Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
V == x
Prop == <>(y = 0)
====
