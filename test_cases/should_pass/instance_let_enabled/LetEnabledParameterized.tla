---- MODULE LetEnabledParameterized ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
I(k) == INSTANCE MidLetEnabled WITH q <- x, r <- k
Inv == I(0)!All
====
