---- MODULE UnnamedLeaf ----
EXTENDS Naturals
CONSTANT c
VARIABLE z
Val == z
Const == c
Deep == INSTANCE UnnamedInner WITH c <- c + 1
====
