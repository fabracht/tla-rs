---- MODULE unnamed_instance_cycle ----
INSTANCE InstA

VARIABLES x

Init == x = 0

Next == x' = x
====
