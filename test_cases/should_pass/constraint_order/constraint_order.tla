---- MODULE constraint_order ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
f == [i \in 0..3 |-> TRUE]
Low == x <= 3
AC == f[x']
====
