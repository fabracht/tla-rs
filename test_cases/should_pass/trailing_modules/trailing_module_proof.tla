---- MODULE trailing_module_proof ----
EXTENDS Naturals, B
VARIABLE x
Init == x = 0
Next == x < V /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x <= 9
====
---- MODULE A ----
EXTENDS Naturals
W == 1
THEOREM T == W = 1
BY DEF MODULE A
====
---- MODULE B ----
V == 2
====
