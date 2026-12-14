---- MODULE power_chain ----
EXTENDS Integers
VARIABLE x
V == 2 ^ 3 ^ 2
Init == x = V
Next == UNCHANGED x
====
