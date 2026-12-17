---- MODULE PNTop2 ----
EXTENDS Naturals
CONSTANT e
VARIABLE z
Base == 10 * e
Q(x) == INSTANCE PNLeaf WITH c <- x + Base
R(x, y) == INSTANCE PNMid2 WITH d <- x - y + e
L == INSTANCE PVLeaf WITH Lim <- e
GetQ(y) == Q(y)!Get
GetRK(p) == R(p, 1)!K!Get
Grow == L!Inc
====
