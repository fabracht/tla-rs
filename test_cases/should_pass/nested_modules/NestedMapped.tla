---- MODULE NestedMapped ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Named == INSTANCE NestedMiddle WITH y <- x, k <- 1
Constant == INSTANCE NestedMiddle WITH y <- 0, k <- 1
Param(n) == INSTANCE NestedMiddle WITH y <- x, k <- n
Inv ==
  /\ Named!I!Foo = 11 + x
  /\ Named!Bar = 11 + x
  /\ Constant!I!Step
  /\ Constant!Enabled
  /\ Param(1)!I!Foo = 11 + x
  /\ Param(1)!Bar = 11 + x
====
