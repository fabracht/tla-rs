---- MODULE many_combinations ----
EXTENDS Naturals
VARIABLES a, b, c
Init == a = 0 /\ b = 0 /\ c = 0
Next == a' \in 0..20 /\ b' \in 0..20 /\ c' = a' + b'
Inv == c # 40
====
