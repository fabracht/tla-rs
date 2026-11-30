---- MODULE constant_override_target ----
CONSTANTS N
VARIABLE x
Base == 1
Init == x = Base
Next == UNCHANGED x
Inv == x = 2
====
