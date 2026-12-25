---- MODULE ExtendedStepFunction ----
EXTENDS StepWrappers
VARIABLE x

a ** b == a' = b
First(p) == LET q == p[1] IN q ** 1

Init == x = 0
Next ==
    /\ x' \in 0..3
    /\ LET f == [k \in 1..2 |-> x + k]
           q == f[1]
       IN ~Set(q, 2)
    /\ ~First([k \in 1..2 |-> x + k])
    /\ LET r[n \in 0..2] == IF n = 0 THEN x ELSE r[n - 1]
       IN ~(r[2] ** 3)
====
