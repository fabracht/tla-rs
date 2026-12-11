---- MODULE generation_order ----
VARIABLE x
Init == x = 0
A == x = 0 /\ x' = 1
B == x = 0 /\ x' = 2
C == x = 1 /\ x' = 10
Next == A \/ B \/ C
InvA == x /= 2
InvB == x /= 10
SC == x /= 10
====
