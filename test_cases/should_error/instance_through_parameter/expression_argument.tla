---- MODULE expression_argument ----
EXTENDS Naturals
VARIABLES x, y
P(v) == INSTANCE M1 WITH s <- v
Act(w) == P(w)!Step /\ UNCHANGED y
Next == Act(x + 0)
Inv == x <= 3 /\ y <= 3
Init == x = 0 /\ y = 0
====
