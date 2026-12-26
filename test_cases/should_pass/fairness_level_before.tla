---- MODULE fairness_level_before ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
A == Next /\ TLCGet("level") < 3
Spec == Init /\ [][Next]_x /\ WF_x(A)
P == <>(x = 1)
Q == <>(x = 2)
====
