---- MODULE instance_infix_let ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == LET I == INSTANCE WIM2 WITH \preceq <- \leq IN I!Ok /\ ~I!Bad
====
