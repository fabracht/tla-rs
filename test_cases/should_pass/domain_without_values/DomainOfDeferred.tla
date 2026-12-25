---- MODULE DomainOfDeferred ----
EXTENDS Naturals
VARIABLE x
f[a \in {0, 1}, d \in {"Up"}] == a
Inv == LET g == f[x, "Stationary"] IN DOMAIN [y \in {0} |-> g] = {0}
Init == x = 0
Next == x' = 1 - x
====
