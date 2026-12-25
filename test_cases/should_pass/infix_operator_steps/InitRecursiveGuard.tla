---- MODULE InitRecursiveGuard ----
EXTENDS Integers
VARIABLES x, y
RECURSIVE All(_, _)
All(P(_), n) == IF n = 0 THEN TRUE ELSE P(n) /\ All(P, n - 1)
RECURSIVE Held(_, _)
Held(p, n) == IF n = 0 THEN p ELSE Held(p, n - 1)
Init == /\ (x = 0 \/ x = 1)
        /\ \E i \in 0..2 : y = i
        /\ All(LAMBDA i : x < i, 1)
        /\ Held(y \in 1..3, 2)
Next == UNCHANGED <<x, y>>
====
