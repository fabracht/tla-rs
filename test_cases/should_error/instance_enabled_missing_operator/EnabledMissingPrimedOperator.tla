---- MODULE EnabledMissingPrimedOperator ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
I == INSTANCE MidMP WITH q <- x, r <- 0
Inv == I!MEn
====
