---- MODULE chosen ----
EXTENDS Naturals
VARIABLE f
S == 0..9
Init == f = [i \in 1..2 |-> 0]
Next == \E i \in 1..2 : f[i] < 8 /\ f' = [f EXCEPT ![i] = CHOOSE y \in S : y = @ + 1]
====
