---- MODULE COBase ----
EXTENDS Naturals
CONSTANT Step(_, _)
VARIABLE y
Init == y = 0
Next == y < 4 /\ Step(y, y')
====
