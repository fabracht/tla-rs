---- MODULE MidPar ----
EXTENDS Naturals
VARIABLES q, r
J(c) == INSTANCE AbsP WITH y <- q, w <- r, C <- c
MEn == ENABLED J(1)!ANext
MEnF == ENABLED (J(1)!ANext /\ r' = r)
====
