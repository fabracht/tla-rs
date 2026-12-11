---- MODULE constant_override_next ----
CONSTANT B
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x = 0
====
