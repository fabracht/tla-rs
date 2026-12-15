---- MODULE RefinementMissingModule ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
A == INSTANCE NoSuchAbstractModule WITH y <- x
Refinement == A!Spec
====
