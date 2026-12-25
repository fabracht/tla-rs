---- MODULE ExtendedStepWrapped ----
EXTENDS StepOperators
VARIABLE x
Into(a, b) == Set(a, b)
Init == x = 0
Next == x' \in 0..3 /\ x < 3 /\ ~Into(x, 0) /\ ~Differ(x, 1)
OnlyThree == [][LET q == x IN Set(q, 3)]_x
====
