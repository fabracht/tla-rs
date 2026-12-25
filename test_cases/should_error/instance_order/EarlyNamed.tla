---- MODULE EarlyNamed ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
M == INSTANCE OrderMiddle
Inv == M!Early = 10
====
