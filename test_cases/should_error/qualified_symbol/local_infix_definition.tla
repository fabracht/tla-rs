---- MODULE local_infix_definition ----
EXTENDS Integers, Sequences
VARIABLE x
I == INSTANCE LocalInfix
Init == x = 0
Next == UNCHANGED x
Inv == I!\prec(2, 1)
====
