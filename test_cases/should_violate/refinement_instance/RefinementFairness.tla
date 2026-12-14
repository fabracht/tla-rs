---- MODULE RefinementFairness ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
A == INSTANCE RefAbs WITH y <- x
Refinement == A!Spec
====
