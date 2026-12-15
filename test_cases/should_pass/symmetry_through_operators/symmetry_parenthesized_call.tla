---- MODULE symmetry_parenthesized_call ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
P2(S, T) == Permutations(S)
Sym == (P2({a, b}, {c}))
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
