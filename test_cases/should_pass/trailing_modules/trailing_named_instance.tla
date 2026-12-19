---- MODULE trailing_named_instance ----
EXTENDS Naturals
VARIABLE x
A == INSTANCE Other WITH y <- x
Spec == x = 0 /\ [][x' = 1 - x]_x
Inv == A!TypeOK
====
---- MODULE Other ----
VARIABLE y
TypeOK == y \in {0, 1}
====
