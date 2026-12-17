---- MODULE PNMid ----
EXTENDS Naturals
CONSTANT d
Twice == 2 * d
K == INSTANCE PNLeaf WITH c <- Twice + 1
Get == d
GetK == K!Get
====
