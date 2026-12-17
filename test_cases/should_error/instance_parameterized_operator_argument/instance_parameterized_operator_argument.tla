---- MODULE instance_parameterized_operator_argument ----
EXTENDS Naturals
VARIABLE v
I == INSTANCE IPOLeaf WITH c <- 1, x <- v
P(n) == INSTANCE IPOLeaf WITH c <- n, x <- v
Init == v = 0
Next == UNCHANGED v
Inv == I!Twice(P(3)!Add1, 0) = 6
====
