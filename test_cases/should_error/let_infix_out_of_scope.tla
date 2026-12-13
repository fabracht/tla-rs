---- MODULE let_infix_out_of_scope ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Inv == (LET a \succ b == a > b IN 2 \succ 1) /\ 2 \succ 1
====
