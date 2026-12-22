---- MODULE trailing_root_proof_text_after ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x <= 9
THEOREM T == Spec => []Inv
BY DEF MODULE trailing_root_proof_text_after
====
just text here
---- MODULE Q ----
x y z
====
