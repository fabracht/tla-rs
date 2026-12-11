---- MODULE generation_generated ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {0, 10}
Next == x < 3 /\ x' \in {x + 1, x + 2}
Generated == (0 :> 1) @@ (10 :> 2) @@ (1 :> 3) @@ (2 :> 4) @@ (3 :> 6) @@ (4 :> 8)
Inv == TLCGet("generated") = Generated[x]
====
