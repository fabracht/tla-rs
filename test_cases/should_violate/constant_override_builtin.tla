---- MODULE constant_override_builtin ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Init == x \in Nat
Next == UNCHANGED x
Inv == x = 0
====
