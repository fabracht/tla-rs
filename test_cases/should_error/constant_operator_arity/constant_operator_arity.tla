---- MODULE constant_operator_arity ----
EXTENDS Naturals
CONSTANT F(_)
G(x, z) == x + z
VARIABLE y
Init == y = F(1)
Next == UNCHANGED y
====
