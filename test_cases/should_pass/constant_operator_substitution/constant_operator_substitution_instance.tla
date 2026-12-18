---- MODULE constant_operator_substitution_instance ----
EXTENDS Naturals
CONSTANT Step(_, _)
VARIABLE y
MCStep(old, new) == new = old + 1 \/ new = old + 3
B == INSTANCE COBase
Init == B!Init
Next == B!Next
====
