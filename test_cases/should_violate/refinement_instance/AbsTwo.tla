---- MODULE AbsTwo ----
EXTENDS Naturals
VARIABLES y, w
vars == <<y, w>>
Init == y = 0 /\ w = 0
Next == w' = w + 1 /\ y' = y
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
====
