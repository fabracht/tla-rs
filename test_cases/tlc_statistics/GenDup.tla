---- MODULE GenDup ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == \/ \E i \in 1..3 : x' = (x + 1) % 6
        \/ x' = (x + 2) % 6
Inv == TLCGet("generated") < 5
====
