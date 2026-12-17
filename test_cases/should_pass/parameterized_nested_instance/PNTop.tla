---- MODULE PNTop ----
EXTENDS Naturals
CONSTANT e
Base == 10 * e
J == INSTANCE PNMid WITH d <- e + Base
INSTANCE PNLeaf WITH c <- e + 100
Q(x) == INSTANCE PNLeaf WITH c <- x + e
GetJ == J!Get
GetJK == J!K!Get
GetJGetK == J!GetK
GetQ(y) == Q(y)!Get
====
