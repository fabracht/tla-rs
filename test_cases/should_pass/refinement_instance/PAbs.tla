---- MODULE PAbs ----
EXTENDS Naturals
VARIABLE y
Next == y' = 1 - y
Spec == [][Next]_y /\ WF_y(Next)
====
