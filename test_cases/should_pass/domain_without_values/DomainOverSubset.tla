---- MODULE DomainOverSubset ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == DOMAIN [i \in SUBSET {1} |-> 1 \div 0] = {{}, {1}}
====
