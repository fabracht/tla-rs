---- MODULE InitInv ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..5
Next == x' = (x + 1) % 6
Safe == x # 3
====
