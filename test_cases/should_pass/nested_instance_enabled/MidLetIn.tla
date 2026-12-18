---- MODULE MidLetIn ----
EXTENDS Naturals
VARIABLES q, r
MA == LET J == INSTANCE AbsT WITH y <- q, w <- r IN J!ANext
MEn == ENABLED (LET J == INSTANCE AbsT WITH y <- q, w <- r IN J!ANext) /\ ENABLED MA
MEnF == LET J == INSTANCE AbsT WITH y <- q, w <- r IN ENABLED J!ANext
====
