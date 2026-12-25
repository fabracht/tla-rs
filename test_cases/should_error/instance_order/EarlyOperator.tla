---- MODULE EarlyOperator ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Early == F(1)
LOCAL INSTANCE OrderLibrary
Inv == Early = 2
====
