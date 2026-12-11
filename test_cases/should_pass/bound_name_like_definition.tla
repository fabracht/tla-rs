---- MODULE bound_name_like_definition ----
EXTENDS Integers
VARIABLE x
S(n) == 0..n
n(k) == x + k
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == \A i \in S(2) : []<>(x = i)
====
