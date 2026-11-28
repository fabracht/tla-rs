---- MODULE XS ----
EXTENDS Naturals
VARIABLE sim
a \sim b == a + b
Step == sim < 2 /\ sim' = (sim \sim 1)
====
