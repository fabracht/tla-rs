---- MODULE MidLetProperty ----
EXTENDS Naturals
VARIABLES q, r
MNext == q' = (q + 1) % 3 /\ r' = r
MEn == LET J == INSTANCE AbsT WITH y <- q, w <- r IN ENABLED J!ANext
MSpec == LET J == INSTANCE AbsT WITH y <- q, w <- r IN []<>~ENABLED J!ANext
FairSpec == LET J == INSTANCE AbsT WITH y <- q, w <- r IN WF_<<q, r>>(J!ANext)
====
