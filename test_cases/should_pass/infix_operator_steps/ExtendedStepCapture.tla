---- MODULE ExtendedStepCapture ----
EXTENDS StepOperators
VARIABLES x, y

Some(r) == \E q \in 0..1 : Set(r + q, 2)
Every(r) == \A q \in 0..1 : Set(r + q, 2 + q)
Chosen(r) == Set(r + (CHOOSE q \in 1..2 : q = 1), 2)
Mapped(r) == Set(r + [q \in 1..2 |-> q][1], 2)
Kept(r) == \A n \in {q \in 0..2 : q = 1} : Set(r + n, 2)
Bound(r) == LET q == 1 IN Set(r + q, 2)
Called(r) == LET F(q) == q IN Set(r + F(1), 2)
Again(r) == LET q[n \in 0..1] == IF n = 0 THEN 1 ELSE q[n - 1] IN Set(r + q[1], 2)
Infixed(r) == LET a ## b == a - b IN Set(r ## 1, 1)

Init == x = 0 /\ y = 0
Next ==
    \/ x' \in 0..3 /\ LET q == x
                         F(a) == a + q
                         s[n \in 0..1] == IF n = 0 THEN q + 1 ELSE s[n - 1]
                     IN \/ y' = 1 /\ Some(F(1))
                        \/ y' = 2 /\ Every(F(1))
                        \/ y' = 3 /\ Chosen(F(1))
                        \/ y' = 4 /\ Mapped(F(1))
                        \/ y' = 5 /\ Kept(F(1))
                        \/ y' = 6 /\ Bound(F(1))
                        \/ y' = 7 /\ Called(F(1))
                        \/ y' = 8 /\ Again(F(1))
                        \/ y' = 9 /\ Bound(s[1])
    \/ x' \in 0..3 /\ y' = 10 /\ LET q == x IN LET a ## b == a + b + q IN Infixed(1 ## 0)
====
