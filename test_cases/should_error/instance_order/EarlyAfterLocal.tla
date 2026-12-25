---- MODULE EarlyAfterLocal ----
EXTENDS Naturals, OrderLocal
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Early == Ten
LOCAL INSTANCE OrderLibrary
Inv == Early = 10
====
