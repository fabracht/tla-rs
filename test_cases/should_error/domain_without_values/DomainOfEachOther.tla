---- MODULE DomainOfEachOther ----
EXTENDS Naturals
VARIABLE x
RECURSIVE f
RECURSIVE g
f == [n \in DOMAIN g |-> 0]
g == [n \in DOMAIN f |-> 0]
Init == x = 0
Next == UNCHANGED x
Inv == 1 \in DOMAIN f
====
