---- MODULE MidLetInfix ----
EXTENDS Naturals
VARIABLES q, r
a ++ b == LET J == INSTANCE AbsT WITH y <- q, w <- r IN J!ANext /\ a = b
MNext == q' = (q + 1) % 3 /\ r' = r
FairSpec == WF_<<q, r>>(q' = q /\ 1 ++ 1)
====
