---- MODULE M2 ----
EXTENDS Naturals
VARIABLE y
Help(b) == ENABLED (y' = 0 /\ b = y + 1)
En(a) == Help(a)
Wrap(a) == En(a)
====
