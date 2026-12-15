---- MODULE symmetry_override_reverse ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Pick(S, T) == Permutations(S)
Sym == Pick({a, b}, {c})
Other == Permutations({a, b})
Init == x \in {a, b}
Next == x' \in {a, b}
====
