---- MODULE instance_infix_user_operator ----
EXTENDS Naturals
VARIABLE x
a \prec b == a <= b
I == INSTANCE WM WITH \preceq <- \prec, Bot <- 0
Init == x = 0
Next == UNCHANGED x
Inv == I!Ok /\ I!Mix
====
