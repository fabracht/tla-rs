---- MODULE invariant_before_refinement_init ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 5}
Next == x < 3 /\ x' = x + 1
Low == TRUE
Inv == x # 5
A == INSTANCE GenerationAbstract WITH y <- x
ASpec == A!Spec
====
