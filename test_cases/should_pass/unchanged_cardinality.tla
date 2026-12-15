---- MODULE unchanged_cardinality ----
EXTENDS Naturals, FiniteSets
VARIABLES S
Init == S = {1}
Next == S' \in SUBSET {1, 2, 3} /\ UNCHANGED Cardinality(S)
Inv == Cardinality(S) = 1
====
