---- MODULE NestedInstancedNamesHolder ----
EXTENDS Naturals, NestedInstancedNamesBase
---- MODULE Variable ----
INSTANCE NestedInstancedNamesLeaf WITH w <- 0, k <- 1
Use == w + D
On == ENABLED (w' = w + 1 /\ w < 2)
====
---- MODULE Constant ----
INSTANCE NestedInstancedNamesLeaf WITH w <- 0, k <- 1
Use == k + D
====
---- MODULE Local ----
INSTANCE NestedInstancedNamesLocal
Use == m + One
====
V == INSTANCE Variable
C == INSTANCE Constant
L == INSTANCE Local
====
