---- MODULE two_level_parameter ----
EXTENDS Naturals
VARIABLES x, y
P(v) == INSTANCE M1 WITH s <- v
B(v) == P(v)!Step
A(w) == B(w) /\ UNCHANGED y
Next == A(x)
Inv == x <= 3 /\ y <= 3
Init == x = 0 /\ y = 0
====
