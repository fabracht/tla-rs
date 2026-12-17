---- MODULE named_of_unnamed ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE MO WITH o <- x
Next == (I!Step /\ UNCHANGED y) \/ (y < 2 /\ y' = y + 1 /\ UNCHANGED x)
Inv == (x < 3) = ENABLED I!Step
Init == x = 0 /\ y = 0
====
