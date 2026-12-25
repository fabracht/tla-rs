---- MODULE UnnamedMiddle ----
EXTENDS Naturals
CONSTANT d
VARIABLE u
L == INSTANCE UnnamedLeaf WITH z <- u, c <- d
Twice == L!Val + L!Val
====
