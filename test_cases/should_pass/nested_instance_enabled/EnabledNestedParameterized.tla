---- MODULE EnabledNestedParameterized ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
I == INSTANCE MidPar WITH q <- 0, r <- 0
Inv == I!MEn /\ ~I!MEnF
====
