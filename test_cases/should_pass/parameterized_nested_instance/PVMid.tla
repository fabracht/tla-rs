---- MODULE PVMid ----
EXTENDS Naturals
VARIABLE y
CONSTANT M
J == INSTANCE PVLeaf WITH z <- y, Lim <- M
Step == J!Inc
Stay == J!Keep
====
