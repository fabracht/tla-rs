---- MODULE LiveFail ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3 \/ x' = x
Spec == Init /\ [][Next]_x
Prop == <>(x = 2)
====
