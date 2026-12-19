---- MODULE InfixFairMid ----
EXTENDS Naturals
VARIABLES q, r
a ++ b == r = 0 /\ a = b
MNext == q' = (q + 1) % 3 /\ r' = r
MBase == q = 0 /\ r = 0 /\ [][MNext]_<<q, r>>
SpecInfix == MBase /\ WF_<<q, r>>(r' = r + 1 /\ q' = q /\ 1 ++ 1)
====
