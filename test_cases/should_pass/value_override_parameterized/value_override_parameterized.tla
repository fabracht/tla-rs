---- MODULE value_override_parameterized ----
EXTENDS Naturals
F(y) == y
VARIABLE x
Init == x = F(1)
Next == x' = x
InvValue == x = 3
====
