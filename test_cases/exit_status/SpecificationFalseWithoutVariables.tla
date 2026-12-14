---- MODULE SpecificationFalseWithoutVariables ----
EXTENDS Naturals
Spec == FALSE /\ [][TRUE]_<<>>
Inv == 1 + 1 = 2
====
