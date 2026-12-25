---- MODULE FilterOverIntersection ----
EXTENDS Integers, FiniteSets
VARIABLE x
W[z \in (SUBSET {1}) \cap {{1}, {}}] == 0
Init == x = 0
Next == x' = 1 - x
Inv == {1} \in {s \in DOMAIN W : 1 \div Cardinality(s) = 1}
====
