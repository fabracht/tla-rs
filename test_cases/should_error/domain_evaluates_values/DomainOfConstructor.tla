---- MODULE DomainOfConstructor ----
EXTENDS Naturals
VARIABLE x
Inv == DOMAIN [y \in {0} |-> <<1>>[x + 5]] = {0}
Init == x = 0
Next == x' = 1 - x
====
