---- MODULE action_constraint ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 6 /\ (x' = x + 1 \/ x' = x + 2)
OneStep == x' - x = 1
InvRange == x \in 0..7
====
