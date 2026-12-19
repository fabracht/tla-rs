---- MODULE SAbs ----
EXTENDS Naturals
VARIABLE y
Act == y = 1 /\ y' = 5
SSpec == [][TRUE]_y /\ SF_y(Act)
WSpec == [][TRUE]_y /\ WF_y(Act)
====
