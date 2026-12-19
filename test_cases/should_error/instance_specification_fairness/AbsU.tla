---- MODULE AbsU ----
EXTENDS Naturals
VARIABLES y, w
avars == <<y, w>>
ANext == y' = 1 - y /\ UNCHANGED w
ASpec == y = 0 /\ w = 0 /\ [][ANext]_avars /\ WF_avars(ANext)
====
