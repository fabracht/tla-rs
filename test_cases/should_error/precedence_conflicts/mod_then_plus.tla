---- MODULE mod_then_plus ----
EXTENDS Integers
VARIABLE x
V == 7 % 2 + 1
Init == x = V
Next == UNCHANGED x
====
