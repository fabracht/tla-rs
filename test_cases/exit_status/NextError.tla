---- MODULE NextError ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = CHOOSE y \in {} : TRUE
====
