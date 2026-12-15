---- MODULE module_scoped_value ----
EXTENDS MSVLimits
VARIABLES x, y
B == INSTANCE MSVBase WITH H <- {1, 2}
NoVal == 7
Init == x \in {B!NoVal, NoVal} /\ y \in Range
Next == UNCHANGED <<x, y>>
====
