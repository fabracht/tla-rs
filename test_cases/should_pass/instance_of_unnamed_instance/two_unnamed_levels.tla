---- MODULE two_unnamed_levels ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE MP WITH p <- x
Next == I!Run /\ UNCHANGED y
Inv == x <= 3 /\ y <= 3
Init == x = 0 /\ y = 0
====
