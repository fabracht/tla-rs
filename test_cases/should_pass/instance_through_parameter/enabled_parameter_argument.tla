---- MODULE enabled_parameter_argument ----
EXTENDS Naturals
VARIABLES x, y
P(v) == INSTANCE M1 WITH s <- v
Act(w) == P(w)!Step /\ UNCHANGED y
Next == Act(x)
Inv == (x < 3) = ENABLED Act(x)
Init == x = 0 /\ y = 0
====
