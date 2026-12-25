---- MODULE NestedFairnessShared ----
EXTENDS Naturals
VARIABLE x
---- MODULE Clash ----
VARIABLE y
Step == y' = 1 /\ x' = 0
Fair == WF_y(Step)
====
C == INSTANCE Clash WITH y <- x
Init == x = 0
Next == x' = 1 - x
Live == C!Fair
====
