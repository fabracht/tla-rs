---- MODULE init_let_operators_one_name ----
EXTENDS Naturals
VARIABLE x
B(c) == LET F(d) == x = d IN F(c)
A(a) == LET F(b) == B(b) IN F(a)
Init == A(1) \/ A(2)
Next == UNCHANGED x
====
