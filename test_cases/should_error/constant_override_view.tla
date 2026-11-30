---- MODULE constant_override_view ----
EXTENDS Naturals
CONSTANTS N
VARIABLE x
V == x
Init == x = 0
Next == x < 3 /\ x' = x + 1
====
