---- MODULE trailing_property ----
EXTENDS Naturals
VARIABLE x
A == INSTANCE Other WITH y <- x
Spec == x = 0 /\ [][x' = 1 - x]_x
Safety == A!Spec
====
---- MODULE Other ----
EXTENDS Naturals
VARIABLE y
Spec == y = 0 /\ [][y' = 1 - y]_y
====
