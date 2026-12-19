---- MODULE RecAbs ----
EXTENDS Naturals
VARIABLE r
Next == r' = [r EXCEPT !.a = r.a + 1]
Spec == [][Next]_r /\ WF_r(Next)
====
