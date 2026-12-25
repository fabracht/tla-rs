---- MODULE NestedInstancedNamesHolder ----
EXTENDS Naturals, NestedInstancedNamesBase
---- MODULE Variable ----
INSTANCE NestedInstancedNamesLeaf WITH w <- 0, k <- 1
Use == w + D
====
V == INSTANCE Variable
====
