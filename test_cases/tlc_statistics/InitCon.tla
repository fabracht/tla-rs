---- MODULE InitCon ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..5
Next == x' = (x + 1) % 6
Bound == x < 3
====
