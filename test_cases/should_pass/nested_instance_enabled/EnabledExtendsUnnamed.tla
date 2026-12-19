---- MODULE EnabledExtendsUnnamed ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
INSTANCE MidExt WITH q <- 0, r <- 0
Inv == MEn /\ ~MEnF
====
