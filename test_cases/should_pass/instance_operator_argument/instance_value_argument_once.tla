---- MODULE instance_value_argument_once ----
EXTENDS Naturals, TLC
VARIABLE v
K == INSTANCE IOAOnce WITH Lim <- 5
I == INSTANCE IOAOnce WITH Lim <- 0
P(n) == INSTANCE IOAOnce WITH Lim <- n
Init == TLCSet(1, 0) /\ v = 0
Next == \/ v = 0 /\ v' = I!Thrice(K!Bump)
        \/ v = 15 /\ v' = P(1)!Thrice(K!Bump) + 1
EvaluatedOnce == TLCGet(1) = IF v = 0 THEN 0 ELSE IF v = 15 THEN 1 ELSE 2
====
