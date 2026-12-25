---- MODULE EarlyWith ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
P == INSTANCE OrderParameter WITH c <- Ten
INSTANCE OrderLibrary
Inv == P!C = 10
====
