---- MODULE InfixStepCapture ----
EXTENDS Integers
VARIABLES x, y

a ** b == a' = b
Reached(v) == \E q \in 0..1 : (v + q) ** 2
Reach(v) == \E i \in 0..1 : (v + i) ** 2
Pick(i) == LET s[n \in 0..2] == IF n = 0 THEN i ELSE s[n - 1] IN Reach(s[2])
Far(p) == LET q == p IN LET F(a) == a + q IN Reached(F(1))

Init == x = 0 /\ y = 0
Next ==
    \/ x' \in 0..3 /\ y' = 1 /\ Pick(x)
    \/ x' \in 0..3 /\ y' = 2 /\ Far(x)
====
