---- MODULE FilterOverDomain ----
EXTENDS Naturals
VARIABLE x
W == [i \in 1..2 |-> i]
Init == x = 0
Next == UNCHANGED x
Inv == 1 \in {i \in DOMAIN W : 1 \div (2 - i) > 0}
====
