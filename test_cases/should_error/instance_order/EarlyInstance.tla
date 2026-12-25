---- MODULE EarlyInstance ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Early == K!One
INSTANCE OrderLibrary
Inv == Early = 1
====
