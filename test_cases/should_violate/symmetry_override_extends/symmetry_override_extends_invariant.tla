---- MODULE symmetry_override_extends_invariant ----
EXTENDS SymmetryOverrideLib
VARIABLE x
Sym == Permutations({a, b})
Init == x = a
Next == x' \in {a, b}
Inv == x # b
====
