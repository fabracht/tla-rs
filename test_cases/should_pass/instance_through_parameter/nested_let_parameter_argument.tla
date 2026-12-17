---- MODULE nested_let_parameter_argument ----
EXTENDS Naturals
VARIABLES x, y
P(v) == INSTANCE M1 WITH s <- v
Act(w) == LET c == w IN LET d == c IN P(d)!Step /\ UNCHANGED y
Next == Act(x)
Inv == x <= 3 /\ y <= 3
Init == x = 0 /\ y = 0
====
