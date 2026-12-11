---- MODULE theorem_constant_ignored ----
EXTENDS A, Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == T
====
