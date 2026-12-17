---- MODULE instance_parameterized_operator_argument_action ----
EXTENDS Naturals
VARIABLE v
I == INSTANCE IPOLeaf WITH c <- 1, x <- v
P(n) == INSTANCE IPOLeaf WITH c <- n, x <- v
Init == v = 0
Next == I!Act(P(3)!Step)
====
