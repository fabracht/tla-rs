---- MODULE ConViol ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1 \/ x' = x + 3
Bound == x < 2
Safe == x # 3
====
