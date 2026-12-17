---- MODULE random_subset_unsupported ----
EXTENDS Naturals, FiniteSets, Randomization
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == Cardinality(RandomSubset(1, {1, 2})) = 1
====
