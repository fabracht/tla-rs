---- MODULE theorem_extended_substituted ----
EXTENDS A
VARIABLE x
Bound == 5
One == 1
Init == x = 0
Next == x' = (x + 1) % 3
Ok == x < Bound + 1
====
