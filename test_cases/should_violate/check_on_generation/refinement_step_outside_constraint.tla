---- MODULE refinement_step_outside_constraint ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = IF x = 1 THEN 3 ELSE x + 1
SC == x < 2
A == INSTANCE GenerationAbstract WITH y <- x
ASpec == A!Spec
====
