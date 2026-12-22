---- MODULE points ----
EXTENDS Integers
VARIABLE x
Has500[limit \in SUBSET Int] == 500 \in limit
Init == x = 0
Next == x < 5 /\ x' = x + 1
Inv == /\ ~Has500[0..100]
       /\ Has500[Nat]
====
