---- MODULE instance_infix_substitution_value ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE WM WITH \preceq <- \geq, Bot <- 0
Init == x = 0
Next == UNCHANGED x
Inv == I!Ok
====
