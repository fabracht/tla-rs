---- MODULE refinement_after_invariant ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 3
Low == x <= 2
InvSmall == x < 3
A == INSTANCE AbsStep WITH y <- x
====
