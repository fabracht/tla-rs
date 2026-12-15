---- MODULE EarlyDup ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x' = 1
        \/ x' = 1
        \/ x' = 2
Inv == x # 2
====
