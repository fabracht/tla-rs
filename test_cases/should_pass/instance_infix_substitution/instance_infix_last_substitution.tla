---- MODULE instance_infix_last_substitution ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE WM WITH Bot <- 0, \preceq <- <
Init == x = 0
Next == UNCHANGED x
Inv == I!Ok /\ I!Mix
====
