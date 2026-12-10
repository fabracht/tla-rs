---- MODULE label_on_infix_operand ----
EXTENDS Naturals

VARIABLE x

Init == x = 0

Next == x < 5 /\ lbl :: x' = x + 1

Inv == x # 2
====
