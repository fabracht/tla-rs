---- MODULE EnabledPath ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
I == INSTANCE MidPath WITH q <- 0, r <- 0
Inv == I!MEn /\ ~I!MEnF
====
