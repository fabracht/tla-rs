---- MODULE Inv ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x < 5 /\ x' = x + 1 /\ UNCHANGED y
        \/ y < 5 /\ y' = y + 1 /\ UNCHANGED x
Safe == x + y < 5
====
