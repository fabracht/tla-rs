---- MODULE cardinality_without_finitesets ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
InvCount == Cardinality({1, 2}) = 2
====
