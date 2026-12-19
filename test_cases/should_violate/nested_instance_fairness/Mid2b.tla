---- MODULE Mid2b ----
EXTENDS Naturals
VARIABLES q, r
J == INSTANCE AbsT WITH y <- q, w <- r
MSpec == q = 0 /\ r = 0 /\ [][J!ANext]_<<q, r>> /\ WF_<<q, r>>(J!ANext)
====
