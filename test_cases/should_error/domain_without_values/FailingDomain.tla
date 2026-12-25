---- MODULE FailingDomain ----
EXTENDS Naturals
VARIABLE x
W == [i \in 1..(1 \div x) |-> i]
Init == x = 0
Next == UNCHANGED x
Inv == {} \subseteq DOMAIN W
====
