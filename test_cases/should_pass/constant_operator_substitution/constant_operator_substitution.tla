---- MODULE constant_operator_substitution ----
EXTENDS Naturals
CONSTANT F(_)
G(x) == x + 1
VARIABLE y
Init == y = F(1)
Next == y < 5 /\ y' = F(y)
====
