---- MODULE MG ----
EXTENDS Naturals
CONSTANT dummy
P(v) == INSTANCE M1 WITH s <- v
Go(w) == P(w)!Step
====
