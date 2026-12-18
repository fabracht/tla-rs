---- MODULE EnabledLetInside ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
I == INSTANCE MidLetIn WITH q <- 0, r <- 0
Inv == I!MEn /\ ~I!MEnF
====
