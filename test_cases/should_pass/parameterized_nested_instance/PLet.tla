---- MODULE PLet ----
EXTENDS Naturals
CONSTANT e
GetLet == LET L == INSTANCE PNLeaf WITH c <- e + 1 IN L!Get
GetLetP(y) == LET L(x) == INSTANCE PNLeaf WITH c <- x + e IN L(y)!Get
====
