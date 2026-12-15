---- MODULE unbounded_quantifier_invariant ----
VARIABLE x

Init == x = 0

Next == x' = x

Inv == \E y : y = x

====
