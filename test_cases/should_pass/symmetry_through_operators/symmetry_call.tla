---- MODULE symmetry_call ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
PermsOf(X) == Permutations(X)
Sym == PermsOf({a, b, c})
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
