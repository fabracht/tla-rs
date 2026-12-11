---- MODULE theorem_extended ----
EXTENDS A
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x < Helper
====
