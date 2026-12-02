---- MODULE operator_parameter_call_recursive ----
EXTENDS Integers
VARIABLE x
RECURSIVE KeepN(_, _, _)
KeepN(T(_), s, k) == IF k = 0 THEN {e \in s : T(e)} ELSE KeepN(T, s, k - 1)
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == \A i \in KeepN(LAMBDA n : n < 3, {0, 1, 2, 5}, 1) : []<>(x = i)
====
