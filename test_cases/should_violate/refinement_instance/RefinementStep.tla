---- MODULE RefinementStep ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 2
Spec == Init /\ [][Next]_x
A == INSTANCE RefAbsBound WITH y <- x, Limit <- 3
Refinement == A!Spec
====
