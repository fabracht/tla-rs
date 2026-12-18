---- MODULE constant_operator_substitution_with ----
EXTENDS Naturals
CONSTANT F(_, _)
VARIABLE y
MCStep(old, new) == new = old + 1 \/ new = old + 3
B == INSTANCE COBase WITH Step <- F
Init == B!Init
Next == B!Next
====
