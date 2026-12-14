---- MODULE init_let_operator_calls ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..2 /\ \E i \in 0..99 : \E j \in 0..99 : LET P(a, b) == a + b + x >= 0 IN P(i, j)
Next == UNCHANGED x
====
