---- MODULE ExtendedStepLetOperator ----
EXTENDS StepLetOperators
VARIABLE x

Init == x = 0
Next == x' \in 0..3 /\ ~Named(x) /\ ~Infix(x)
====
