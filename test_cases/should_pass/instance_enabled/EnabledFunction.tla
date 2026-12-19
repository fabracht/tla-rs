---- MODULE EnabledFunction ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
I == INSTANCE FunAbs WITH f <- [i \in 1..2 |-> x]
Inv == I!En /\ ~I!En2
====
