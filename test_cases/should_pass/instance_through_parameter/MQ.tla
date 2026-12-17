---- MODULE MQ ----
EXTENDS Naturals
VARIABLE t
Q(u) == INSTANCE M1 WITH s <- u
Go == Q(t)!Step
====
