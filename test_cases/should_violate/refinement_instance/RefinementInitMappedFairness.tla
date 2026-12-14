---- MODULE RefinementInitMappedFairness ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
A == INSTANCE RefAbs WITH y <- IF x = 0 THEN 1 ELSE 0
Refinement == A!Spec
====
