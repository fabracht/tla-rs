---- MODULE ActProp ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4 \/ x' = (x + 2) % 4
Spec == Init /\ [][Next]_x
Grows == [][x' > x]_x
====
