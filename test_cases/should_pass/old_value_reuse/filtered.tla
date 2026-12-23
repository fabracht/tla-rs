---- MODULE filtered ----
EXTENDS Naturals
VARIABLE f
S == 0..5
Init == f = [i \in 1..2 |-> {}]
Next == \E i \in 1..2, k \in S : f' = [f EXCEPT ![i] = @ \cup {k}]
Inv == \A i \in 1..2 : [f EXCEPT ![i] = {y \in S : y \notin @}][i] = S \ f[i]
====
