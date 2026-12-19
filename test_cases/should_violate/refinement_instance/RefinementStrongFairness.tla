---- MODULE RefinementStrongFairness ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 4]_x /\ WF_x(x' = (x + 1) % 4)
I == INSTANCE SAbs WITH y <- x % 2
Refinement == I!SSpec
====
