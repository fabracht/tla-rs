---- MODULE assume_cardinality_without_finitesets ----
EXTENDS Naturals
ASSUME Cardinality({1}) = 1
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x \in 0..2
====
