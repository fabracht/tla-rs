---- MODULE ExtEn ----
EXTENDS Naturals
VARIABLES q, r
J == INSTANCE AbsT WITH y <- q, w <- r
XEn == ENABLED J!ANext
XEnF == ENABLED (J!ANext /\ r' = r)
====
