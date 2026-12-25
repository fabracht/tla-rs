---- MODULE domain ----
EXTENDS Naturals, FiniteSets
VARIABLE f
Init == f = [i \in 1..2 |-> 0]
Next == \E i \in 1..2 :
    /\ f[i] < 4
    /\ f' = [f EXCEPT ![i] =
               LET g[x \in 1..2] == 6 \div (2 - @)
               IN  (Cardinality(DOMAIN g) + @) - 1]
====
