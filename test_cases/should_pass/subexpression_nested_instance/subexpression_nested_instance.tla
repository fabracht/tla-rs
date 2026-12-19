---- MODULE subexpression_nested_instance ----
EXTENDS Naturals
VARIABLE x
K == INSTANCE NestedMid WITH d <- 3, w <- x
Checks == /\ K!Second = 13
          /\ K!Bounded
          /\ K!B!Op!2 = 12
ASSUME Checks
Init == x = 1
Next == x' = x
Inv == K!Second = 13
====
