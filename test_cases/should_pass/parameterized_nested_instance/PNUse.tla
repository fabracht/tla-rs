---- MODULE PNUse ----
EXTENDS Naturals
VARIABLE w
INSTANCE PNTop2 WITH e <- 4, z <- w
UseQ == GetQ(1) = 41 /\ GetRK(5) = 24
====
