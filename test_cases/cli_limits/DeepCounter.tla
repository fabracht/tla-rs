---- MODULE DeepCounter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 150 /\ x' = x + 1
Spec == Init /\ [][Next]_x
InvBound == x <= 150
====
