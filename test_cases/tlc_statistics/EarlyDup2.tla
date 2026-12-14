---- MODULE EarlyDup2 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ \E i \in 1..2 : x < 2 /\ x' = x + 1
        \/ x = 1 /\ x' = 5
Inv == x # 5
====
