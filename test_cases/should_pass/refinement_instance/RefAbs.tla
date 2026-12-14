---- MODULE RefAbs ----
EXTENDS Naturals
VARIABLE y
vars == <<y>>
Init == y = 0
Next == y' = 1 - y
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
====
