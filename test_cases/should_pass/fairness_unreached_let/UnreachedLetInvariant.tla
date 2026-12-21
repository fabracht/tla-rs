---- MODULE UnreachedLetInvariant ----
EXTENDS Naturals
VARIABLE x
f[a \in {0, 1}, d \in {"Up"}] == a
Inv == LET g == f[x, "Stationary"] IN x = 5 => g = 0
Spec == x = 0 /\ [][x' = 1 - x]_x
====
