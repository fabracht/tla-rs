---- MODULE EnabledLet ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x

Inv == LET L == INSTANCE Mid2 WITH q <- 0, r <- 0 IN L!MEn /\ ~L!MEnF
====
