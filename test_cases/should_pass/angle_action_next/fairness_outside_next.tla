---- MODULE fairness_outside_next ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
A == x = 5 /\ x' = 0
Spec == Init /\ [][Next]_x /\ WF_x(Next) /\ WF_x(A)
Live == []<>(x = 0)
====
