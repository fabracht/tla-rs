---- MODULE instance_operator_argument_action ----
EXTENDS Naturals
VARIABLE v
Step(a) == v' = a % 3
I == INSTANCE IOAHM WITH c <- 1, x <- v
P(k) == INSTANCE IOAHM WITH c <- k, x <- v
U == INSTANCE IOAMid WITH c <- 4, x <- v
Init == v = 0
Next == I!Act(Step) \/ P(2)!Act(LAMBDA a : v' = (a + 1) % 5) \/ U!Act(LAMBDA a : v' = (a + 5) % 7)
====
