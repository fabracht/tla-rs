---- MODULE primed_let_recursive_function ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (LET f[n \in 0..3] == IF n = 0 THEN x ELSE f[n-1] + 1 IN f[2])' = x + 3
====
