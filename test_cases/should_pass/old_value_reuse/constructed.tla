---- MODULE constructed ----
EXTENDS Naturals
CONSTANT P
VARIABLE f
Init == f = [p \in P |-> [q \in P |-> 0]]
Next == \E p \in P : f[p][p] < 4 /\ f' = [f EXCEPT ![p] = [q \in P |-> @[q] + 1]]
====
