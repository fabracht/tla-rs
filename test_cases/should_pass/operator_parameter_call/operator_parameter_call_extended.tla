---- MODULE operator_parameter_call_extended ----
EXTENDS Integers, Sequences, TLC, KALib
VARIABLE x
Range(s) == {s[j] : j \in DOMAIN s}
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == \A i \in Range(Keep(LAMBDA n : n < 3, <<0, 1, 2, 5>>)) : []<>(x = i)
====
