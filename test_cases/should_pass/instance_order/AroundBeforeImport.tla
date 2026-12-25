---- MODULE AroundBeforeImport ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
INSTANCE OrderParameter WITH c <- 1
---- MODULE Nested ----
E == C
INSTANCE OrderParameter WITH c <- 2
F == C
====
I == INSTANCE Nested
Inv == C = 1 /\ I!E = 1 /\ I!F = 1
====
