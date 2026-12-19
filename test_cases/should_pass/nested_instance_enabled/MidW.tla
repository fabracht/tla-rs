---- MODULE MidW ----
EXTENDS Naturals
VARIABLES q, r
J == INSTANCE AbsM WITH y <- q, w <- r
MSpec == [][J!ANext]_<<q, r>> /\ WF_<<q, r>>(J!ANext)
====
