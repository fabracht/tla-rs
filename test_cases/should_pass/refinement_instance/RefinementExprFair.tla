---- MODULE RefinementExprFair ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4
Spec == Init /\ [][Next]_x /\ WF_x(Next)
A == INSTANCE RefAbs WITH y <- x % 2
Refinement == A!Spec
====
