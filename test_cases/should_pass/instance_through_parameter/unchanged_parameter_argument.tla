---- MODULE unchanged_parameter_argument ----
EXTENDS Naturals
VARIABLES x, y
P(v) == INSTANCE M1 WITH s <- v
Act(w) == P(w)!Step /\ UNCHANGED y
Tick(w) == y < 2 /\ y' = y + 1 /\ P(w)!Keep
Next == Act(x) \/ Tick(x)
Inv == x <= 3 /\ y <= 3
Init == x = 0 /\ y = 0
====
