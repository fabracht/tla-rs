---- MODULE ActionProperty ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x < 3 /\ x' = x + 1) \/ (x = 3 /\ x' = 0)
Spec == Init /\ [][Next]_x
Mono == [][x' > x]_x
====
