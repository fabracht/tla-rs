---- MODULE symmetry_override_invariant ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Pick(S, T) == Permutations(S)
Sym == Permutations({a, b})
Other == Pick({a, b}, {c})
Init == x = a
Next == x' \in {a, b}
Inv == x # b
====
