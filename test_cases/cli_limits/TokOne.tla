---- MODULE TokOne ----
CONSTANT P
VARIABLE h
Init == h \in P
Next == \E p \in P : h # p /\ h' = p
Spec == Init /\ [][Next]_h /\ WF_h(Next)
LiveOne == []<>(h = CHOOSE p \in P : TRUE)
====
