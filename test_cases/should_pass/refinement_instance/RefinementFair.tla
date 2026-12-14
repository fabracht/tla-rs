---- MODULE RefinementFair ----
EXTENDS Naturals
VARIABLES x, z
Init == x = 0 /\ z = 0
Next == x' = 1 - x /\ z' = (z + 1) % 3
Spec == Init /\ [][Next]_<<x, z>> /\ WF_<<x, z>>(Next)
A == INSTANCE RefAbs WITH y <- x
Refinement == A!Spec
====
