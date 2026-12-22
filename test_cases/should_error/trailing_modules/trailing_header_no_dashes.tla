---- MODULE trailing_header_no_dashes ----
EXTENDS Naturals, A
VARIABLE x
Init == x = 0
Next == x < V /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x <= 9
====
---- MODULE A
V == 2
====
