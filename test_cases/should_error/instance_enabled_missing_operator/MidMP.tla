---- MODULE MidMP ----
EXTENDS Naturals
VARIABLES q, r
J == INSTANCE AbsM WITH y <- q, w <- r
MEn == ENABLED (J!ANext /\ J!w' > 5)
====
