---- MODULE RefinementMappedFairness ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
A == INSTANCE AbsTwo WITH y <- 0, w <- 0
Refinement == A!Spec
====
