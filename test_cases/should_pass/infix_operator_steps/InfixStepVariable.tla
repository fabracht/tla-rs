---- MODULE InfixStepVariable ----
EXTENDS Integers, StepVariable
a ** b == a' = b
Once(p) == p ** 1

Init == x = 0
Next == x' \in 0..3 /\ ~Once(x)
====
