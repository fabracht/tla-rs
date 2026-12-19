---- MODULE Mid2 ----
EXTENDS Naturals
VARIABLES q, r
J == INSTANCE AbsT WITH y <- q, w <- r
MEn == ENABLED J!ANext
MEnF == ENABLED (J!ANext /\ r' = r)
====
