---- MODULE diameter_outside_constraint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x + 1 \/ x' = 9
Con == x < 3
Diameter == (1 :> 1) @@ (2 :> 1) @@ (4 :> 1) @@ (5 :> 2) @@ (6 :> 2) @@ (7 :> 2) @@ (8 :> 2)
Inv == TLCGet("diameter") = Diameter[TLCGet("generated")]
====
