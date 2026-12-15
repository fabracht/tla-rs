---- MODULE Tok ----
CONSTANT P
VARIABLE h
Get(p) == h # p /\ h' = p
Init == h \in P
Next == \E p \in P : Get(p)
Spec == Init /\ [][Next]_h /\ \A p \in P : WF_h(Get(p))
Live == \A p \in P : []<>(h = p)
====
