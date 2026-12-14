---- MODULE InitDup ----
EXTENDS Naturals
VARIABLE x
Init == x = 1 \/ x = 1 \/ x = 2
Next == x' = x
====
