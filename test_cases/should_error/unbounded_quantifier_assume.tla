---- MODULE unbounded_quantifier_assume ----
VARIABLE x

ASSUME \A a, b : (a = b) \in BOOLEAN

Init == x = 0

Next == x' = x

====
