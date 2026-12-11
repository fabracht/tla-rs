---- MODULE constraint_order_error ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
g == [i \in 0..3 |-> TRUE]
Low == g[x]
AC == x' <= 3
====
