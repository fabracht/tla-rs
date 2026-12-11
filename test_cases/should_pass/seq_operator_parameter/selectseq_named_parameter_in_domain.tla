---- MODULE selectseq_named_parameter_in_domain ----
EXTENDS Naturals, Sequences
VARIABLE x
Small(n) == n < 3
RECURSIVE KeepN(_, _, _)
KeepN(T(_), s, k) == IF k = 0 THEN SelectSeq(s, T) ELSE KeepN(T, s, k - 1)
Range(f) == {f[i] : i \in DOMAIN f}
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == \A i \in Range(KeepN(Small, <<0, 1, 2, 5>>, 1)) : []<>(x = i)
====
