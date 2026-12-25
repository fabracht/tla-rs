---- MODULE InfixSameName ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == \/ x' \in 0..3 /\ LET a ## b == a' = b IN LET q == x IN ~(q ## 1)
        \/ LET a ## b == a = b IN LET q == x IN q ## 7 /\ x' = 9
====
