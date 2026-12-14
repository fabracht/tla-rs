---- MODULE SpecificationWithoutInit ----
EXTENDS Naturals
VARIABLE x
Next == x' = x
Spec == [][Next]_x
====
