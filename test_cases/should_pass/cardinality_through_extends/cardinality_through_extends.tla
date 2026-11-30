---- MODULE cardinality_through_extends ----
EXTENDS Counting
VARIABLE x
Init == x = 0
Next == UNCHANGED x
InvCount == Cardinality({1, 2}) = 2 /\ IsFiniteSet({x})
====
