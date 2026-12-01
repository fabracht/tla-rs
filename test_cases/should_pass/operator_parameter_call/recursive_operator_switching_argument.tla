---- MODULE recursive_operator_switching_argument ----
EXTENDS Integers
VARIABLE x
Pos(e) == e > 0
Neg(e) == e < 0
RECURSIVE Up(_, _)
Up(T(_), k) == IF k = 0 THEN {0, 1, 2} ELSE Up(Pos, k - 1)
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == \A i \in Up(Neg, 1) : []<>(x = i)
====
