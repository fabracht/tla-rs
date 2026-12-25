---- MODULE InfixInitGuard ----
EXTENDS Integers
VARIABLES x, y
RECURSIVE R(_, _)
R(n, g) == IF n = 0 THEN g ELSE R(n - 1, g)
a \prec b == IF a THEN b ELSE ~b
Init == /\ x = 0 \/ x = 1
        /\ y = 0
        /\ R(1, x < 1)
        /\ \E i \in 1..3000000 : TRUE \prec (x < i)
Next == UNCHANGED <<x, y>>
====
