---- MODULE RefinementRepro ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = 1 - x]_x
Abs == INSTANCE RefReproAbs
Refinement == Abs!Spec
====
