---- MODULE instance_infix_named_operator ----
EXTENDS Naturals
VARIABLE x
Lte(a, b) == a <= b
I == INSTANCE WM WITH \preceq <- Lte, Bot <- 0
Init == x = 0
Next == UNCHANGED x
Inv == I!Ok /\ I!Mix
====
