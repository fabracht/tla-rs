---- MODULE refinement_outside_action ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 4 /\ (x' = x + 1 \/ x' = x + 3)
Single == x' = x + 1
A == INSTANCE AbsStep WITH y <- x
====
