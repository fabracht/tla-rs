---- MODULE EnabledNested ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
I == INSTANCE Mid WITH z <- x + 1
Inv == I!MidEn
====
