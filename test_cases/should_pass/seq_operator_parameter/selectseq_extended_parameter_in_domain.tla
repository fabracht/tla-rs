---- MODULE selectseq_extended_parameter_in_domain ----
EXTENDS Naturals, Sequences, KLib
VARIABLE x
Range(f) == {f[i] : i \in DOMAIN f}
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == \A i \in Range(Keep(LAMBDA n : n < 3, <<0, 1, 2, 5>>)) : []<>(x = i)
====
