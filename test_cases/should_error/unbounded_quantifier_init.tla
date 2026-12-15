---- MODULE unbounded_quantifier_init ----
VARIABLE x

Init == x = 0 /\ \A a : a = a

Next == x' = x

====
