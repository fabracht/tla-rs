---- MODULE MidLetInside ----
EXTENDS Naturals
VARIABLES q, r
MEn == ENABLED (LET J == INSTANCE AbsL WITH y <- q, w <- r IN J!ANext /\ ~ENABLED J!ANext)
====
