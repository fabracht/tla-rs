---- MODULE EnabledSuggestion ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
I == INSTANCE AbsX WITH y <- 0, w <- 0
Inv == I!En4
====
