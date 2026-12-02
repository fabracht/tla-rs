---- MODULE refinement_init_outside_constraint ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 5}
Next == x < 3 /\ x' = x + 1
Low == x <= 3
A == INSTANCE RefinementInitAbstract WITH y <- x
====
