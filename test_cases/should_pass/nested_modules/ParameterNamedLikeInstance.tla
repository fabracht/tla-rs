---- MODULE ParameterNamedLikeInstance ----
VARIABLE x
Q(w) == INSTANCE ParameterNamedLikeInstanceOuter WITH k <- w
Init == x = 0
Next == UNCHANGED x
Inv == Q(1)!R(5)!C = 24
====
