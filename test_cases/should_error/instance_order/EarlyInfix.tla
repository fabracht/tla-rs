---- MODULE EarlyInfix ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Early == 1 ++ 1
INSTANCE OrderLibrary
Inv == Early = 2
====
