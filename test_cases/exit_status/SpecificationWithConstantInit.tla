---- MODULE SpecificationWithConstantInit ----
EXTENDS Naturals
VARIABLE x
Next == x' = 0
Spec == TRUE /\ [][Next]_x
====
