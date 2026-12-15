---- MODULE MSNBase ----
EXTENDS Naturals
VARIABLES x
Init == x = 0
Next == x' = (x + 1) % 4
TypeInv == x \in 0..3
AlwaysTrue == TRUE
====
