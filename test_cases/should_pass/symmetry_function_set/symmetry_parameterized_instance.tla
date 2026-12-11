---- MODULE symmetry_parameterized_instance ----
EXTENDS TLC
CONSTANT a, b
VARIABLE x
L(k) == INSTANCE SymmetryIdsParamLib WITH K <- k
Sym == Permutations({a, b}) \cup L(1)!Ids({a, b})
Init == x \in {a, b}
Next == x' \in {a, b}
====
