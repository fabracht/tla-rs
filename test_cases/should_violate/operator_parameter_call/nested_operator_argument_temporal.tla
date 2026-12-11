---- MODULE nested_operator_argument_temporal ----
EXTENDS Integers, ApLib
VARIABLE x
Ev(p) == []<>(x = p)
Thrice(v) == Apply(Ev, v)
Twice(v) == Apply(Thrice, v)
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == Apply(Twice, 5)
====
