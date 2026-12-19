---- MODULE MidDef ----
EXTENDS Naturals
VARIABLES q, r
Id == r
J == INSTANCE AbsT WITH y <- q, w <- Id
MEn == ENABLED J!ANext
MEnF == ENABLED (J!ANext /\ r' = r)
====
