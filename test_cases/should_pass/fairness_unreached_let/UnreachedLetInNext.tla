---- MODULE UnreachedLetInNext ----
EXTENDS Naturals
VARIABLE x
f[a \in {0, 1}, d \in {"Up"}] == a
Init == x = 0
Next == LET g == f[x, "Stationary"] IN x' = 1 - x /\ (x = 5 => g = 0)
====
