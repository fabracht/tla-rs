---- MODULE Dup ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x' = (x + 1) % 4
B == x' = (x + 2) % 4
C == x' = (x + 1) % 4 /\ x > 1
Next == A \/ B \/ C
====
