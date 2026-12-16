---- MODULE instance_infix_lambda ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE WIM2 WITH \preceq <- LAMBDA a, b : a \leq b
Init == x = 0
Next == UNCHANGED x
Inv == I!Ok /\ ~I!Bad
====
