---- MODULE ExtendedStepChain ----
EXTENDS StepWrappers
VARIABLE x
Keep(p) == Via(p, 1)
Init == x = 0
Next == x' \in 0..3 /\ ~Keep(x)
====
