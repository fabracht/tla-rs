---- MODULE LivenessDisjunctionViolated ----
EXTENDS Naturals
VARIABLES p
Init == p = 0
Next == p < 4 /\ p' = p + 1
Spec == Init /\ [][Next]_p /\ WF_p(Next)
QuantifiedOr == \A x \in {4, 5} : <>(p = 7) \/ <>(p = x)
====
