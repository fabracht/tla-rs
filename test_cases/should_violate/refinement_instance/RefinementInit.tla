---- MODULE RefinementInit ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x < 1 /\ x' = x + 1
Spec == Init /\ [][Next]_x
A == INSTANCE RefAbsBound WITH y <- x, Limit <- 1
Refinement == A!Spec
====
