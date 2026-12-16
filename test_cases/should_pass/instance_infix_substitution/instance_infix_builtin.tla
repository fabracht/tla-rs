---- MODULE instance_infix_builtin ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE WIM WITH \preceq <- \leq
Init == x = 0
Next == UNCHANGED x
Inv == I!Ok
====
