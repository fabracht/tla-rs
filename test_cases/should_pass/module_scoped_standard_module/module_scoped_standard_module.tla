---- MODULE module_scoped_standard_module ----
EXTENDS Naturals, FiniteSets
VARIABLES z, w
I == INSTANCE MSBVSets
MyCard(s) == 7
Init == z = I!T /\ w = Cardinality({1, 2, 3})
Next == UNCHANGED <<z, w>>
Replaced == z = 7 /\ w = 7
====
