---- MODULE PropertyStateError ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == <>((IF x = 2 THEN {} ELSE TRUE) /\ x = 5)
====
