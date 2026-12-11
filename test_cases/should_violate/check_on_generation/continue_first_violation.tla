---- MODULE continue_first_violation ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
InvA == x # 1
InvB == x # 1
====
