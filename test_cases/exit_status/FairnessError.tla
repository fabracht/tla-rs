---- MODULE FairnessError ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
A == (IF x = 2 THEN {} ELSE TRUE) /\ x < 3 /\ x' = x + 1
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(A)
Prop == <>(x = 3)
====
