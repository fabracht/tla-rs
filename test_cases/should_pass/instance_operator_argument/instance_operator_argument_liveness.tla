---- MODULE instance_operator_argument_liveness ----
EXTENDS Naturals
VARIABLE v
Seed(a) == a + 10
Step(a) == a < 13 /\ v' = a
I == INSTANCE IOAInit WITH c <- 1, x <- v
P(k) == INSTANCE IOAInit WITH c <- k, x <- v
Init == I!Start(Seed)
Next == P(2)!Act(Step)
CanStep == ENABLED I!Act(Step) <=> v < 12
Spec == Init /\ [][Next]_v /\ WF_v(Next)
Live == <>(v = 12)
====
