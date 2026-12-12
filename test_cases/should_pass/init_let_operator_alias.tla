---- MODULE init_let_operator_alias ----
EXTENDS Naturals
VARIABLE x
Init == \E i \in {1, 2} : LET y == x IN LET F(a) == y = a IN F(i)
Next == UNCHANGED x
====
