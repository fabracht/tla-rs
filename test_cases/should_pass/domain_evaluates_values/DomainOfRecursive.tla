---- MODULE DomainOfRecursive ----
EXTENDS Naturals
VARIABLE x
fr[n \in 0..3] == IF n = 0 THEN <<1>>[x + 5] ELSE fr[n - 1]
Inv == DOMAIN fr = 0..3
Init == x = 0
Next == x' = 1 - x
====
