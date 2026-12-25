---- MODULE DomainOfTuplePattern ----
EXTENDS Integers
VARIABLE x
f[<<p, q>> \in {<<1, 2, 3>>, <<4, x>>}] == p
Init == x = 0
Next == x' = 1 - x
Inv == /\ DOMAIN [<<p, q>> \in {<<1, 2, 3>>} |-> 0] = {<<1, 2, 3>>}
       /\ DOMAIN f = {<<1, 2, 3>>, <<4, x>>}
       /\ f[4, x] = 4
====
