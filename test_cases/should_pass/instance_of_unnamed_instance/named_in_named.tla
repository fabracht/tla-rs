---- MODULE named_in_named ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE MR WITH r <- x
Next == (I!Step /\ UNCHANGED y) \/ (y < 2 /\ y' = y + 1 /\ I!Hold)
Inv == x <= 3 /\ y <= 3
Init == x = 0 /\ y = 0
====
