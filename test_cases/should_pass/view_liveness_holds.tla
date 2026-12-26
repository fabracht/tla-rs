---- MODULE view_liveness_holds ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Next == \/ x = 0 /\ y = 0 /\ x' = 1 /\ y' = 0
        \/ x = 1 /\ y = 0 /\ x' = 0 /\ y' = 1
        \/ x = 0 /\ y = 1 /\ x' = 2 /\ y' = 1
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
V == x
Prop == (y = 1) ~> (x = 2)
====
