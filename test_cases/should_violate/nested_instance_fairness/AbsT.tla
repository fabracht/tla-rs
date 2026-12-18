---- MODULE AbsT ----
EXTENDS Naturals
VARIABLES y, w
avars == <<y, w>>
ANext == w' = w + 1 /\ y' = y
ASpec == y = 0 /\ w = 0 /\ [][ANext]_avars /\ WF_avars(ANext)
====
