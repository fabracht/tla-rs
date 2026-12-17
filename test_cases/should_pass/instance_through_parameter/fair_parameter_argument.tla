---- MODULE fair_parameter_argument ----
EXTENDS Naturals
VARIABLES x, y
P(v) == INSTANCE M1 WITH s <- v
Act(w) == P(w)!Step /\ UNCHANGED y
Flip == y' = 1 - y /\ UNCHANGED x
Init == x = 0 /\ y = 0
Next == Act(x) \/ Flip
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Act(x))
Done == <>(x = 3)
====
