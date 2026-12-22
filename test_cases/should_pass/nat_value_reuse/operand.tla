---- MODULE operand ----
EXTENDS Naturals
VARIABLE x
Allowed(limit) == \A n \in {5, 500} : n \in limit
Small == 0..100
Init == x = 0
Next == x < 5 /\ x' = x + 1
Inv == /\ ~Allowed(Small)
       /\ Allowed(Nat)
====
