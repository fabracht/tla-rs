---- MODULE instance_infix_implicit_value ----
EXTENDS Naturals
VARIABLE x
a \preceq b == a >= b
I == INSTANCE M7
Init == x = 0
Next == UNCHANGED x
Inv == I!D
====
