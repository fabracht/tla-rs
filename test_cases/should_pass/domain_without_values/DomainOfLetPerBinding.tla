---- MODULE DomainOfLetPerBinding ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == \A k \in 1..2 : LET f[i \in 1..2] == IF k = 2 THEN 1 \div 0 ELSE i IN DOMAIN f = 1..2
====
