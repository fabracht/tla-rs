---- MODULE Nested ----
EXTENDS mid
VARIABLE x
Init == x = MidVal
Next == UNCHANGED x
====
