---- MODULE sortseq_parameter_in_domain ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
RECURSIVE SortN(_, _, _)
SortN(C(_, _), s, k) == IF k = 0 THEN SortSeq(s, C) ELSE SortN(C, s, k - 1)
Range(f) == {f[i] : i \in DOMAIN f}
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == \A i \in Range(SortN(LAMBDA a, b : a < b, <<2, 0, 1>>, 1)) : []<>(x = i)
====
