---- MODULE RefinementRecord ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = 1 - x]_x /\ WF_x(x' = 1 - x)
I == INSTANCE RecAbs WITH r <- [a |-> 0, b |-> x - x]
Refinement == I!Spec
====
