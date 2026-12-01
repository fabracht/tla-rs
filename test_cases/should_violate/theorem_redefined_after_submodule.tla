---- MODULE theorem_redefined_after_submodule ----
EXTENDS Naturals
VARIABLE x
---- MODULE Inner ----
THEOREM Bound == TRUE
====
Bound == 5
One == 1
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x <= Bound
====
