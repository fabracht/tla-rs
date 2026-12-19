---- MODULE FairnessParameterized ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P(k) == INSTANCE MidW WITH q <- k, r <- x
Ref == P(0)!MSpec
====
