---- MODULE implicit_substitution ----
EXTENDS Naturals
VARIABLES x, y
P(s) == INSTANCE M1
Act(w) == P(w)!Step /\ UNCHANGED y
Next == Act(x)
Inv == x <= 3 /\ y <= 3
Init == x = 0 /\ y = 0
====
