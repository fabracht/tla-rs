---- MODULE qualified_custom_infix ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE QualBase
P(p) == INSTANCE QualBase
Init == x = 0
Next == x' = x
Inv == /\ I!\prec(1, 2)
       /\ ~I!\prec(2, 1)
       /\ P(0)!\prec(1, 2)
       /\ ~P(0)!\prec(2, 1)
       /\ I!**(2, 3) = 7
====
