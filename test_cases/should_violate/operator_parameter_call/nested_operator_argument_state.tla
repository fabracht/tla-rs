---- MODULE nested_operator_argument_state ----
EXTENDS Integers, ApLib
VARIABLE x
IsZ(v) == x = v
Twice(v) == Apply(IsZ, v)
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == Apply(Twice, 0) => []<>(x = 5)
====
