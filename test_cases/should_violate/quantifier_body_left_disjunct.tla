---- MODULE quantifier_body_left_disjunct ----
EXTENDS Naturals
VARIABLE n
S == {1, 2}
A(t) == n' = n + 1
B(t) == n' = n + 2
C(t) == n' = n + t
Init == n = 0
Next ==
    \E t \in S :
        A(t)
        \/ B(t)
    \/ C(t)
Inv == n =< 3
====
