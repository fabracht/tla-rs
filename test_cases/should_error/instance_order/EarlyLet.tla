---- MODULE EarlyLet ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Early == LET P == INSTANCE OrderParameter WITH c <- Ten IN P!C
INSTANCE OrderLibrary
Inv == Early = 10
====
