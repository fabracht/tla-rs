---- MODULE module_scoped_builtin_value ----
EXTENDS Naturals, FiniteSets
VARIABLES z, w
I == INSTANCE MSBVSets
Init == z = I!T /\ w = Cardinality({1, 2, 3})
Next == UNCHANGED <<z, w>>
Kept == z = 2 /\ w = 3
====
