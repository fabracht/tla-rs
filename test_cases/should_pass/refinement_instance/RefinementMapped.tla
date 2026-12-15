---- MODULE RefinementMapped ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 5 /\ x' = x + 1
Spec == Init /\ [][Next]_x
A == INSTANCE RefAbsBound WITH y <- x \div 2, Limit <- 2
Refinement == A!Spec
====
