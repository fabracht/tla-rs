---- MODULE ArgumentPath ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
N == INSTANCE ArgumentPathMiddle WITH k <- x
Inv == N!R(N!D)!NotOneToThree
====
