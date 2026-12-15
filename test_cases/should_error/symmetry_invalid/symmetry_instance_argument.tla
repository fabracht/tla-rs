---- MODULE symmetry_instance_argument ----
EXTENDS TLC, FiniteSets
CONSTANT a, b, c, S
VARIABLE x
I == INSTANCE SymmetryIdentityLib
Sym == I!Id([{a, b, c} -> {a, b, c}])
Init == x \in {a, b}
Next == x' \in {a, b}
====
