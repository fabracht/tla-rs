---- MODULE fair_named_instance_operator ----
EXTENDS Naturals
VARIABLES x, y
N == INSTANCE MG WITH dummy <- 0
Act(w) == N!Go(w) /\ UNCHANGED y
Flip == y' = 1 - y /\ UNCHANGED x
Init == x = 0 /\ y = 0
Next == Act(x) \/ Flip
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Act(x))
Done == <>(x = 3)
====
