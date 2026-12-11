---- MODULE theorem_in_submodule ----
EXTENDS Naturals
---- MODULE Inner ----
THEOREM T == TRUE
====
CONSTANT T
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == T = 5
====
