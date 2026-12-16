---- MODULE constraint_evaluated_once ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Next == x < 3 /\ x' = x + 1
Inv == TLCGet(1) <= 3
Constr == TLCSet(1, TLCGet(1) + 1)
====
