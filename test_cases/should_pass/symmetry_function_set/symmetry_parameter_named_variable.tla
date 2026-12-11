---- MODULE symmetry_parameter_named_variable ----
EXTENDS TLC, SymmetryIdsLib
CONSTANT a, b
VARIABLE x
Sym == Permutations({a, b}) \cup Ids({a, b})
Init == x \in {a, b}
Next == x' \in {a, b}
====
