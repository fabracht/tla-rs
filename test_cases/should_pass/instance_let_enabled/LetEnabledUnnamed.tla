---- MODULE LetEnabledUnnamed ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
INSTANCE MidLetEnabled WITH q <- x, r <- 0
Inv == All
====
