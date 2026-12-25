---- MODULE OwnInstanceFirst ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
INSTANCE OwnInstance
Inv == K!Reached = 7 /\ K!K!One = 7 /\ Own = 7
====
