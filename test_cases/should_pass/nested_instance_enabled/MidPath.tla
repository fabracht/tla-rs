---- MODULE MidPath ----
EXTENDS Naturals
VARIABLES q, r
J == INSTANCE Mid5 WITH a <- q, b <- r
MEn == ENABLED J!K!ANext
MEnF == ENABLED (J!K!ANext /\ r' = r)
====
