---- MODULE EnabledPrimedOperators ----
EXTENDS Naturals
VARIABLE x
En(a) == ENABLED (a = x + 1 /\ x' = 0)
====
