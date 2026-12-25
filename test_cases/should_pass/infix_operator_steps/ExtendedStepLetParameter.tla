---- MODULE ExtendedStepLetParameter ----
EXTENDS StepLetParameter
VARIABLE x

Init == x = 0
Next == x' \in 0..3 /\ Through(x, 2)
====
