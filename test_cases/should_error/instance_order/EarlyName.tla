---- MODULE EarlyName ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Early == Ten
INSTANCE OrderLibrary
Inv == Early = 10
====
