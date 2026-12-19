---- MODULE FairnessUnnamed ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
INSTANCE MidW WITH q <- 0, r <- x
Ref == MSpec
====
