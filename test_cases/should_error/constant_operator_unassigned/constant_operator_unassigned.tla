---- MODULE constant_operator_unassigned ----
EXTENDS ConstantOperatorLocalHelper, Naturals
CONSTANT F(_)
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == F(1) = 101 /\ Foo = 101
====
