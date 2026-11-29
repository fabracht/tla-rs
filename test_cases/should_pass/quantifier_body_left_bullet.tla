---- MODULE quantifier_body_left_bullet ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \E p \in 1..2 : /\ x < 2
                       /\ x' = x + p
Inv == x <= 3
====
