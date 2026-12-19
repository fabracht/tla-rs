---- MODULE RefinementTuple ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 4]_x /\ WF_x(x' = (x + 1) % 4)
I == INSTANCE TupAbs WITH p <- <<x % 2, (x + 1) % 2>>
Refinement == I!Spec
====
