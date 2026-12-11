---- MODULE let_operators_named_alike ----
EXTENDS Naturals, ApLib
VARIABLES x, y
Inner(v) == LET H(z) == x + z IN Apply(H, v)
f[k \in {0}] == LET H(z) == Inner(z) IN Apply(H, k)
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 3 /\ y' = f'[0]
Inv == y = (x + 2) % 3 \/ (x = 0 /\ y = 0)
====
