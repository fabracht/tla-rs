---- MODULE DomainOfDefinition ----
EXTENDS Naturals
VARIABLE x
fd[n \in {0, 1}] == <<1>>[x + 5]
Inv == DOMAIN fd = {0, 1}
Init == x = 0
Next == x' = 1 - x
====
