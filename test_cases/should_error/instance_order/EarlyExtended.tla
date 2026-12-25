---- MODULE EarlyExtended ----
EXTENDS Naturals, OrderMiddle
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Early = 10
====
