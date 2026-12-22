---- MODULE EarlyUnnamed ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
INSTANCE OrderMiddle
Inv == Early = 10
====
