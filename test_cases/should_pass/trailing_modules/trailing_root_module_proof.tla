---- MODULE trailing_root_module_proof ----
EXTENDS Naturals, B
VARIABLE x
Init == x = 0
Next == x < V /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x <= 9
THEOREM T == Spec => []Inv
BY DEF MODULE trailing_root_module_proof
====
---- MODULE B ----
V == 2
====
---- MODULE C ----
EXTENDS Naturals
Inv == x < 1
Init == x = 5
====
