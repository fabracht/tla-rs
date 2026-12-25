---- MODULE NestedReplacementLibrary ----
EXTENDS Naturals
---- MODULE Before ----
Op(n) == n
====
---- MODULE OwnOp ----
EXTENDS Before
OwnValue == Op(1)
====
Op(n) == 9
---- MODULE AroundOp ----
AroundValue == Op(1)
---- MODULE Deeper ----
DeeperValue == Op(2)
====
D == INSTANCE Deeper
====
====
