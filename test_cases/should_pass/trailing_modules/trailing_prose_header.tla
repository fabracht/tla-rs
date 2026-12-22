---- MODULE trailing_prose_header ----
EXTENDS Naturals, B
VARIABLE x
Init == x = 0
Next == x < V /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x <= 9
====
---- MODULE sizes are listed here
---- MODULE B ----
V == 2
====
