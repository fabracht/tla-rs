---- MODULE PrimedLetInner ----
EXTENDS Naturals
VARIABLE y
En(a) == ENABLED (a = 1 /\ y' = 0)
Eq(a) == a = 1
====
