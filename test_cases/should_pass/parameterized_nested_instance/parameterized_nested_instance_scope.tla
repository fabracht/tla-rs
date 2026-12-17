---- MODULE parameterized_nested_instance_scope ----
EXTENDS Naturals
CONSTANT c
VARIABLES u, w
P(e) == INSTANCE PNTop2 WITH z <- u
S(x) == INSTANCE PNTop2 WITH e <- x, z <- u
N == INSTANCE PNTop2 WITH e <- 2, z <- u
U == INSTANCE PNUse
Init == u = 0 /\ w = 0
Next == \/ P(2)!Grow /\ UNCHANGED w
        \/ S(3)!L!Inc /\ UNCHANGED w
        \/ N!Grow /\ w' = 1 - w
Clash == /\ P(1)!GetQ(2) = 12 /\ S(1)!GetQ(2) = 12 /\ S(c)!Q(c)!Get = 77
         /\ S(1)!Q(c)!Get = 17 /\ N!Q(1)!Get = 21
Deep == /\ P(1)!R(5, 2)!K!Get = 12 /\ S(2)!GetRK(4) = 15 /\ N!R(4, 1)!K!Get = 15
        /\ N!GetRK(3) = 12
Range == u \in 0..3
Imported == U!UseQ
====
