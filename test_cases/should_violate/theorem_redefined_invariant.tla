---- MODULE theorem_redefined_invariant ----
EXTENDS Naturals
VARIABLE x
---- MODULE Inner ----
THEOREM Inv == TRUE
====
Init == x = 0
Next == x' = 1 - x
Inv == x < 1
====
