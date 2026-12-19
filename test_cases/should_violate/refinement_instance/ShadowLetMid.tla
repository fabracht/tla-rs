---- MODULE ShadowLetMid ----
EXTENDS Naturals
VARIABLES q, r
MNext == q' = (q + 1) % 3 /\ r' = r
Act(Foo) == r' = r + Foo /\ q' = q
MBase == q = 0 /\ r = 0 /\ [][MNext]_<<q, r>>
SpecParameter == MBase /\ WF_<<q, r>>(Act(1))
SpecQuantifier == MBase /\ WF_<<q, r>>(\E Foo \in {1} : r' = r + Foo /\ q' = q)
SpecLet == MBase /\ WF_<<q, r>>(LET Foo == 1 IN r' = r + Foo /\ q' = q)
Foo == LET K == INSTANCE ShadowLetAbs WITH y <- q, w <- r IN K!W0
====
