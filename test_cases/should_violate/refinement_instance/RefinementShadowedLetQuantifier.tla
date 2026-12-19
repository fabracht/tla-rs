---- MODULE RefinementShadowedLetQuantifier ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
I == INSTANCE ShadowLetMid WITH q <- x, r <- 0
Refinement == I!SpecQuantifier
====
