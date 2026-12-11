---- MODULE theorem_instanced ----
EXTENDS Naturals
INSTANCE A
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x < 1
====
