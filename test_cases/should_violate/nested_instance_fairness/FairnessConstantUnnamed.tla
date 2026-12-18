---- MODULE FairnessConstantUnnamed ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
INSTANCE Mid2b WITH q <- 0, r <- 0
Ref == MSpec
====
