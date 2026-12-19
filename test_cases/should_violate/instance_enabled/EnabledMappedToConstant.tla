---- MODULE EnabledMappedToConstant ----
EXTENDS Naturals
VARIABLE x
IInit == x = 0
INext == x' = 1 - x
ISpec == IInit /\ [][INext]_x
A == INSTANCE AbsE WITH y <- x, w <- 0
Refinement == []A!NotEn
====
