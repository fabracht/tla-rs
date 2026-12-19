---- MODULE EnabledNestedParameterizedUnnamed ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
INSTANCE MidPar WITH q <- 0, r <- 0
Inv == MEn /\ ~MEnF
====
