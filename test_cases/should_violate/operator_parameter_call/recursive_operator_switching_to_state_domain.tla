---- MODULE recursive_operator_switching_to_state_domain ----
EXTENDS Integers
VARIABLE x
StateSet(v) == {x + v}
ConstSet(v) == {v}
RECURSIVE D(_, _)
D(T(_), k) == IF k = 0 THEN T(0) ELSE D(StateSet, k - 1)
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == \A i \in D(ConstSet, 1) : [](x = i)
====
