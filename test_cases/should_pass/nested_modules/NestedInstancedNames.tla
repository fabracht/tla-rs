---- MODULE NestedInstancedNames ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
w == 50
k == 60
INSTANCE NestedInstancedNamesLeaf WITH w <- 0, k <- 1
H == INSTANCE NestedInstancedNamesHolder WITH w <- x, k <- 7
Inv ==
  /\ H!V!Use = x + 1
  /\ H!C!Use = 7 + 1
  /\ H!L!Use = 9 + 1
  /\ (H!V!On <=> x < 2)
====
