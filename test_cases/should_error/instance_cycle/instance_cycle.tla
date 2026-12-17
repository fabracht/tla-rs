---- MODULE instance_cycle ----
I == INSTANCE InstA

VARIABLES x

Init == x = 0

Next == x' = x
====
