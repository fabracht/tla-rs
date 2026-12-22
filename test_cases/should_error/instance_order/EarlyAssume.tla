---- MODULE EarlyAssume ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
ASSUME Ten = 10
INSTANCE OrderLibrary
Inv == x < 3
====
