---- MODULE MidLetOut ----
EXTENDS Naturals
VARIABLES q, r
MEn == LET J == INSTANCE AbsL WITH y <- q, w <- r IN ENABLED J!ANext
====
