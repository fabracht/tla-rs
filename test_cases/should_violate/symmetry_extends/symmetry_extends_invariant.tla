---- MODULE symmetry_extends_invariant ----
EXTENDS SymmetryExtendsLib
VARIABLE x
Init == x = a
Next == x' \in {a, b}
Inv == x # b
====
