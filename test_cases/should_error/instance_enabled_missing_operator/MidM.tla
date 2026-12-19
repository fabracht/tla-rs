---- MODULE MidM ----
EXTENDS Naturals
VARIABLES q, r
J == INSTANCE AbsM WITH y <- q, w <- r
MEn == ENABLED (J!ANext /\ J!Missing)
====
