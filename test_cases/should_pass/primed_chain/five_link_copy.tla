---- MODULE five_link_copy ----
EXTENDS Naturals, FiniteSets, Sequences
VARIABLES x, a, b, c, d, e
Init == x = 0 /\ a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ e = 0
Next == x < 3 /\ x' = x + 1 /\ a' = a /\ b' = a' /\ c' = b' /\ d' = c' /\ e' = d'
Inv == e = 0
====
