---- MODULE PILStep ----
CONSTANT c
VARIABLE x
GoA(k) == x' = 0 /\ k = c
GoB(k) == x' = 1 /\ k = 2
Step(k) == GoA(k) \/ GoB(k)
====
