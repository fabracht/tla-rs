---- MODULE action_constraint_error ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
f == [i \in 0..1 |-> TRUE]
AC == f[x']
Prop == [][x' /= 2]_x
====
