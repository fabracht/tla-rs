---- MODULE DomainOfItself ----
EXTENDS Naturals
VARIABLE x
RECURSIVE f
f == [n \in DOMAIN f |-> 0]
Init == x = 0
Next == UNCHANGED x
Inv == DOMAIN f = {}
====
