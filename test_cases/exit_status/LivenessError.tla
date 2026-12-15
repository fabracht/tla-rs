---- MODULE LivenessError ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
P == <>((CHOOSE y \in {} : TRUE) = 1)
====
