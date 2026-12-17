---- MODULE parameterized_instance_capture ----
EXTENDS Naturals
VARIABLES x, w
P(k) == INSTANCE PCMid
D(k) == INSTANCE PCLeaf WITH z <- 5, k <- 7
I(k) == INSTANCE PCLeaf WITH z <- 5
V(k) == INSTANCE PVKMid WITH y <- x
Init == x = 0 /\ w = <<0, 0, 0>>
Next == x < 3 /\ V(10)!J!Inc /\ w' = <<P(1)!GetJ, D(1)!Get, I(1)!Get>>
Inv == x \in 0..3 /\ w \in {<<0, 0, 0>>, <<12, 12, 6>>}
====
