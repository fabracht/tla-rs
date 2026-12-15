---- MODULE SymGrow ----
CONSTANT P
VARIABLE x
Init == x = {}
Next == \/ \E p \in P \ x : x' = x \cup {p}
        \/ x = P /\ x' = {}
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == []<>(x = {})
====
