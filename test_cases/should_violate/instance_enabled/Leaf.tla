---- MODULE Leaf ----
EXTENDS Naturals
VARIABLE w
LeafEn == ENABLED (w = 2 /\ w' = w + 1)
====
