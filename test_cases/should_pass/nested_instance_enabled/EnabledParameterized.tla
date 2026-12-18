---- MODULE EnabledParameterized ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
P(k) == INSTANCE Mid2 WITH q <- k, r <- 0
Inv == P(0)!MEn /\ ~P(1)!MEnF
====
