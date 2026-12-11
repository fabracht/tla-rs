---- MODULE outside_constraint_level ----
EXTENDS Naturals, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Step == x < 2 /\ x' = x + 1 /\ UNCHANGED y
Toggle == y = 0 /\ y' = 1 /\ UNCHANGED x
Leave == x' = 7 /\ y' = 0
Next == Step \/ Toggle \/ Leave
Inside == x /= 7
Inv == x = 7 => TLCGet("level") < 4
====
