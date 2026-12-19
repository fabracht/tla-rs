---- MODULE RefinementParameterizedExpr ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 4]_x /\ WF_x(x' = (x + 1) % 4)
P(c) == INSTANCE PAbs WITH y <- (x + c) % 2
Refinement == P(1)!Spec
====
