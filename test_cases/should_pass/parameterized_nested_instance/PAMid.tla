---- MODULE PAMid ----
EXTENDS Naturals
CONSTANT d
J == INSTANCE PALeaf WITH c <- d + 1
Q(x) == INSTANCE PALeaf WITH c <- x * d
GetJ == J!Get
GetQ(x) == Q(x)!Get
====
