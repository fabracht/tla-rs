---- MODULE EnabledSameName ----
EXTENDS Naturals
VARIABLE q
Init == q = 0
Next == q' = 1 - q
I == INSTANCE Mid2 WITH r <- 0
Inv == I!MEn /\ ~I!MEnF
====
