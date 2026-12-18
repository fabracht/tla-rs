---- MODULE extends_instance_cycle ----
EXTENDS ExtA

VARIABLES x

Init == x = 0

Next == x' = x
====
