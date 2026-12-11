---- MODULE refinement_outside_constraint ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 4 /\ (x' = x + 1 \/ x' = x + 3)
Low == x <= 2
A == INSTANCE AbsStep WITH y <- x
====
